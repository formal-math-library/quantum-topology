/-
Stages with systems in standard position.
-/
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Halves
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Bends
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideHeight
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SidesFlow
import Canon.Trisection.Proofs.Standard.SideSystems
import Canon.Trisection.Proofs.Standard.Extension
import Canon.Trisection.Proofs.Standard.Chain
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Invariance.Naturality

/-!
# Stages with systems in standard position

Two systems of curves are in standard position with `k` shared curves when `k` of the curves are
common to both and each of the others meets its partner once and misses the rest.  A splitting
with a map of the one half to the other fixing the surface has one system bounding discs on both
sides; so the halves of the boundary of the model one-handlebody, carried by any diffeomorphism,
give a stage whose systems are one and the same.  Lifts keep standard position.

## Main definitions and results

* `HandleCalculus.Standard.IsPattern`: standard position.
* `HandleCalculus.Standard.exists_patternStage`: along bends of the standard splitting there are
  stages in standard position.
* `HandleCalculus.Standard.exists_levelDiffeomorph`: the surfaces of two collars of one side.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Standard

open Canon Canon.CodeValue Bridge Bridge.Stable Manifold3

section Pattern

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {g : ℕ}

/-- The curves `x` and `y` are in standard position with `k` shared curves: `k` pairs of partners
have the same points, the other partners meet once, and curves which are not partners miss. -/
def IsPattern (k : ℕ) (x y : Fin g → SimpleClosedCurve (𝓡 2) F) : Prop :=
  ∃ s : Finset (Fin g), s.card = k ∧ (∀ i ∈ s, (x i).range = (y i).range) ∧
    (∀ i ∉ s, (x i).MeetsOnce (y i)) ∧ ∀ i j, i ≠ j → Disjoint (x i).range (y j).range

variable {F' : Type} [TopologicalSpace F'] [T2Space F']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] [IsManifold (𝓡 2) ∞ F']

omit [T2Space F] [T2Space F'] [IsManifold (𝓡 2) ∞ F] [IsManifold (𝓡 2) ∞ F'] in
/-- A local diffeomorphism injective near two curves meeting once carries them to such curves. -/
theorem meetsOnce_of_injOn {f : F → F'} {O : Set F} (hi : InjOn f O)
    (hf : ∀ p ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f p) {γ δ : SimpleClosedCurve (𝓡 2) F}
    {γ' δ' : SimpleClosedCurve (𝓡 2) F'} (h : γ.MeetsOnce δ) (hγ : γ.range ⊆ O)
    (hδ : δ.range ⊆ O) (hγ' : ∀ t, γ' t = f (γ t)) (hδ' : ∀ t, δ' t = f (δ t)) :
    γ'.MeetsOnce δ' := by
  have hr : ∀ {c : SimpleClosedCurve (𝓡 2) F} {c' : SimpleClosedCurve (𝓡 2) F'},
      (∀ t, c' t = f (c t)) → c'.range = f '' c.range := fun {c c'} e => by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext e)
  refine ⟨fun s t e => ?_, ?_⟩
  · rw [hγ', hδ'] at e
    have hp : γ s = δ t := hi (hγ (mem_range_self s)) (hδ (mem_range_self t)) e
    have hl := hf _ (hγ (mem_range_self s))
    rw [velocity_of_map hγ' (hl.mdifferentiableAt (by simp)),
      velocity_of_map hδ' ((hf _ (hδ (mem_range_self t))).mdifferentiableAt (by simp)), ← hp]
    set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      differential (𝓡 2) (𝓡 2) f (γ s)
    show Submodule.span ℝ {L (γ.velocity s), L (δ.velocity t)} = ⊤
    rw [← image_pair, ← ContinuousLinearMap.coe_coe, Submodule.span_image, h.1 s t hp,
      Submodule.map_top]
    exact LinearMap.range_eq_top.2 (bijective_differential hl (by simp)).2
  · rw [hr hγ', hr hδ', ← hi.image_inter hγ hδ]
    exact ((hi.mono (inter_subset_left.trans hγ)).ncard_image).trans h.2

end Pattern

variable {M : ClosedOrientedManifold 3} {m g k : ℕ}

/-- A lift keeps standard position, with as many shared curves. -/
theorem Stage.isPattern_of_liftsTo {σ : Stage M m g} {τ : Stage M m (g + 1)} (hl : σ.LiftsTo τ)
    (h : IsPattern k σ.left.curve σ.right.curve) : IsPattern k τ.left.curve τ.right.curve := by
  obtain ⟨f, O, hlift, -⟩ := hl
  obtain ⟨s, hs, heq, hmeet, hoff⟩ := h
  have hl' : ∀ i, (τ.left.curve i.succ).range = f '' (σ.left.curve i).range := fun i => by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext (hlift.left_succ i))
  have hr' : ∀ i, (τ.right.curve i.succ).range = f '' (σ.right.curve i).range := fun i => by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext (hlift.right_succ i))
  refine ⟨s.map ⟨Fin.succ, Fin.succ_injective g⟩, by rw [Finset.card_map, hs],
    fun i hi => ?_, fun i hi => ?_, fun i j hij => ?_⟩
  · obtain ⟨i, hi', rfl⟩ := Finset.mem_map.1 hi
    simp only [Embedding.coeFn_mk]
    rw [hl', hr', heq i hi']
  · cases i using Fin.cases with
    | zero => exact hlift.meetsOnce
    | succ i =>
      exact meetsOnce_of_injOn hlift.injOn hlift.isLocalDiffeomorphAt
        (hmeet i fun h => hi (Finset.mem_map.2 ⟨i, h, rfl⟩)) (hlift.left_subset i)
        (hlift.right_subset i) (hlift.left_succ i) (hlift.right_succ i)
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j =>
        exact hlift.left_disjoint.mono_right (hr' j ▸ image_mono (hlift.right_subset j))
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        exact (hlift.right_disjoint.mono_right (hl' i ▸ image_mono (hlift.left_subset i))).symm
      | succ j =>
        rw [hl', hr']
        exact disjoint_image_image fun a ha b hb e => disjoint_left.1 (hoff i j fun e' => hij
          (e' ▸ rfl)) ha
          (hlift.injOn (hlift.left_subset i ha) (hlift.right_subset j hb) e ▸ hb)

/-- The surfaces of two collars of one side correspond by their middles. -/
theorem exists_levelDiffeomorph {F F' : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [TopologicalSpace F']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {C : F × ℝ → X} {C' : F' × ℝ → X} {U : Set X}
    (h : IsSideCollar C U) (h' : IsSideCollar C' U) :
    ∃ α : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F', ∀ p, C' (α p, 0) = C (p, 0) := by
  have key : ∀ {F F' : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
      [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] {C : F × ℝ → X}
      {C' : F' × ℝ → X}, IsSideCollar C U → IsSideCollar C' U →
      ∃ α : F → F', ContMDiff (𝓡 2) (𝓡 2) ∞ α ∧ ∀ p, C' (α p, 0) = C (p, 0) := by
    intro F F' _ _ _ _ C C' h h'
    have hex : ∀ p, ∃ p', C' (p', 0) = C (p, 0) := fun p => by
      obtain ⟨⟨p', t⟩, ⟨-, rfl : t = 0⟩, e⟩ :=
        h'.frontier_eq.le (h.frontier_eq.ge ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩)
      exact ⟨p', e⟩
    choose α hα using hex
    refine ⟨α, fun p₀ => ?_, hα⟩
    have : Nonempty (F' × ℝ) := ⟨(α p₀, 0)⟩
    set Φ := h'.isLocalDiffeomorph.toPartialDiffeomorphOfInjective h'.injective
    have hmem : C (p₀, 0) ∈ range C' := ⟨_, hα p₀⟩
    refine (contMDiffAt_fst.comp p₀ ((Φ.contMDiffOn_invFun.contMDiffAt
      (h'.isLocalDiffeomorph.isOpen_range.mem_nhds hmem)).comp p₀
        (h.isLocalDiffeomorph.contMDiff.comp
          (contMDiff_id.prodMk contMDiff_const) p₀))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p => ?_)
    show α p = (invFun C' (C (p, 0))).1
    rw [← hα p, leftInverse_invFun h'.injective]
  obtain ⟨α, hα, hαe⟩ := key h h'
  obtain ⟨β, hβ, hβe⟩ := key h' h
  exact ⟨{ toFun := α, invFun := β, contMDiff_toFun := hα, contMDiff_invFun := hβ,
           left_inv := fun p => congrArg Prod.fst (h.injective (a₁ := (β (α p), (0 : ℝ)))
             (a₂ := (p, 0)) ((hβe _).trans (hαe p))),
           right_inv := fun p => congrArg Prod.fst (h'.injective (a₁ := (α (β p), (0 : ℝ)))
             (a₂ := (p, 0)) ((hαe _).trans (hβe p))) }, hαe⟩

/-- Systems of two sizes on one connected surface have the same size. -/
theorem genus_eq_of_cutVertex {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {g' : ℕ}
    (x : CutVertex g S.carrier) (y : CutVertex g' S.carrier) : g = g' := by
  obtain ⟨a, -⟩ := x.exists_diffeomorph_standardSurface
  obtain ⟨b, -⟩ := y.exists_diffeomorph_standardSurface
  have h := ((StandardSurface.hasEulerChar_surface g).of_homeomorph a.toHomeomorph.symm).unique
    ((StandardSurface.hasEulerChar_surface g').of_homeomorph b.toHomeomorph.symm)
  omega

/-- A continuous disc in a closed side whose rim goes once round a curve of the surface makes the
curve bound a smooth disc in the side. -/
theorem boundsSmoothDiscIn_of_loopDisc {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    {N : ClosedOrientedManifold 3} {C : F × ℝ → N.carrier} {U : Set N.carrier}
    (hC : IsSideCollar C U) (o : ManifoldOrientation (𝓡 2) F) (γ : SimpleClosedCurve (𝓡 2) F)
    {D : ℂ → N.carrier} (hD : ContinuousOn D (closedBall 0 1))
    (hDm : MapsTo D (closedBall 0 1) (closure U)) (hDi : InjOn D (sphere 0 1))
    (hDr : D '' sphere 0 1 = (fun p => C (p, 0)) '' γ.range) :
    BoundsSmoothDiscIn U ((fun p => C (p, 0)) '' γ.range) := by
  obtain ⟨b, hb, hbt, hbs, -, -⟩ := hC.exists_bandMap o γ
  obtain ⟨D', hD', hsub, heq⟩ := exists_disc_eqOn_sphere hD hDi (a := fun z => C (b z, 0))
    (hbs.continuousOn.mono fun z hz => ne_of_mem_sphere hz one_ne_zero)
    (by rw [hDr, ← image_image (fun p => C (p, 0)) b, hb])
  refine hC.boundsSmoothDiscIn_of_singularDisc o γ hD' (fun z hz => ?_) fun t =>
    (heq (by simp [Complex.norm_exp])).trans (congrArg (fun p => C (p, 0)) (hbt t))
  obtain ⟨w, hw, e⟩ := hsub (mem_image_of_mem D' hz)
  exact e ▸ hDm hw

/-- The boundary of the model has a map of its first half to the second fixing their common
surface. -/
theorem exists_halfReflection (k : ℕ) :
    ∃ R : (PieceSplitting.boundary k).carrier → (PieceSplitting.boundary k).carrier,
      Continuous R ∧ MapsTo R (PieceSplitting.side k 1) (PieceSplitting.side k (-1)) ∧
        EqOn R id (PieceSplitting.side k 1 ∩ PieceSplitting.side k (-1)) := by
  open PieceSplitting in
  have hr : Continuous fun q : EuclideanSpace ℝ (Fin 4) =>
      (!₂[q 0, q 1, q 2, -q 3] : EuclideanSpace ℝ (Fin 4)) := by fun_prop
  have hmem : ∀ x : (PieceSplitting.boundary k).carrier,
      (!₂[incl x 0, incl x 1, incl x 2, -incl x 3] : EuclideanSpace ℝ (Fin 4)) ∈
        range (incl (k := k)) := fun x => by
    rw [range_incl, Model.frontier_model]
    show Model.height k _ = 0
    have h := height_incl x
    simp [Model.height] at h ⊢
    exact h
  choose R hR using hmem
  refine ⟨R, (isClosedEmbedding_incl.isEmbedding.continuous_iff).2 ?_, fun x hx => ?_,
    fun x hx => incl_injective ?_⟩
  · rw [show incl ∘ R = fun x => _ from funext hR]
    exact hr.comp continuous_incl
  · show (0 : ℝ) ≤ -1 * incl (R x) 3
    rw [hR]
    have : (0 : ℝ) ≤ 1 * incl x 3 := hx
    simpa using this
  · have h₁ : (0 : ℝ) ≤ 1 * incl x 3 := hx.1
    have h₂ : (0 : ℝ) ≤ -1 * incl x 3 := hx.2
    have h3 : incl x 3 = 0 := by linarith
    rw [hR]
    ext i
    fin_cases i <;> simp [h3]

variable {Y : ClosedOrientedManifold 3}

/-- Along bends of some splitting of a manifold diffeomorphic to the boundary of the model there
are stages in standard position with as many shared curves as the model has handles. -/
theorem exists_patternStage [ConnectedSpace Y.carrier] {k : ℕ}
    (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (PieceSplitting.boundary k).carrier) :
    ∃ H₁ H₂ : Set Y.carrier, IsSmoothHeegaardSplitting k H₁ H₂ ∧
      ∀ W, Relation.ReflTransGen IsBend (interior H₁) W →
        ∃ (n : ℕ) (τ : Stage Y 0 (k + n)), τ.side = W ∧
          IsPattern k τ.left.curve τ.right.curve := by
  have hs := PieceSplitting.isSmoothHeegaardSplitting_halves k
  obtain ⟨R, hR, hRm, hRe⟩ := exists_halfReflection k
  set H₁ := φ ⁻¹' PieceSplitting.side k 1
  set H₂ := φ ⁻¹' PieceSplitting.side k (-1)
  have hfr : ∀ A : Set (PieceSplitting.boundary k).carrier,
      frontier (φ ⁻¹' A) = φ ⁻¹' frontier A := fun A => (φ.toHomeomorph.preimage_frontier A).symm
  have hsm : ∀ {A}, IsSmoothHandlebody k A → IsSmoothHandlebody k (φ ⁻¹' A) := fun {A} hA => by
    obtain ⟨f, hf, hinj, rfl⟩ := hA
    refine ⟨φ.symm ∘ f, fun q => (hf q).comp _ _ (φ.symm.isLocalDiffeomorph _),
      φ.symm.injective.comp_injOn hinj, ?_⟩
    rw [image_comp]
    exact φ.toEquiv.image_symm_eq_preimage _
  have hsplit : IsSmoothHeegaardSplitting k H₁ H₂ :=
    ⟨hsm hs.isSmoothHandlebody_fst, hsm hs.isSmoothHandlebody_snd,
      by rw [← preimage_union, hs.union_eq_univ, preimage_univ],
      by rw [hfr, ← hs.inter_eq_frontier_fst, preimage_inter],
      by rw [hfr, ← hs.inter_eq_frontier_snd, preimage_inter]⟩
  refine ⟨H₁, H₂, hsplit, fun W hW => ?_⟩
  obtain ⟨N, hg, hcl', -⟩ := exists_node_of_isSmoothHeegaardSplitting hsplit
  have hN : N.middle.lowSide = interior H₁ := by
    rw [← hcl', (isFlatSide_lowSide N).interior_closure]
  set C := N.middle.collar
  have hC : IsSideCollar C (interior H₁) := hN ▸ N.middle.isSideCollar
  have hcl : closure (interior H₁) = H₁ := hN ▸ hcl'
  have hout : closure (closure (interior H₁))ᶜ = H₂ := by
    rw [hC.closure_compl_closure]
    refine subset_antisymm (fun x hx => ?_) fun x hx hi => ?_
    · by_cases h1 : x ∈ H₁
      · exact (hsplit.inter_eq_frontier_fst.ge ⟨subset_closure h1, hx⟩).2
      · exact (hsplit.union_eq_univ.ge (mem_univ x)).resolve_left h1
    · exact (hsplit.inter_eq_frontier_fst.le ⟨interior_subset hi, hx⟩).2 hi
  -- one system with discs in the first half
  obtain ⟨S, m₀, hm₀, ⟨e⟩⟩ := exists_sphereSide k
  obtain ⟨B⟩ := m₀.nonempty_saddleBands
  obtain ⟨α, G, hG, hGi, hGm, hGe⟩ := exists_sideTransfer hm₀ m₀.isSideCollar rfl
    hsplit.isSmoothHandlebody_fst hC hcl
  let x : CutVertex k N.middle.surface.carrier := (B.cutVertex e).map α
  have hx : ∀ i, ∃ D : ℂ → Y.carrier, ContinuousOn D (closedBall 0 1) ∧
      MapsTo D (closedBall 0 1) H₁ ∧ InjOn D (sphere 0 1) ∧
      D '' sphere 0 1 = (fun p => C (p, 0)) '' (x.curve i).range := fun i => by
    obtain ⟨D, hD, -, hDi, hDr, hDb⟩ :=
      (B.boundDisjointDiscsIn_lowSide e.injective).boundsDiscIn i
    have hDc : ContinuousOn D (closedBall 0 1) := hD.continuous.continuousOn
    have hDm : MapsTo D (closedBall 0 1) (closure m₀.lowSide) := fun z hz => by
      rw [← closure_ball (0 : ℂ) one_ne_zero] at hz
      exact closure_mono hDb (image_closure_subset_closure_image hD.continuous ⟨z, hz, rfl⟩)
    refine ⟨G ∘ D, hG.comp hDc hDm, fun z hz => hGm (hDm hz), fun z hz w hw h => ?_, ?_⟩
    · exact hDi (sphere_subset_closedBall hz) (sphere_subset_closedBall hw)
        (hGi (hDm (sphere_subset_closedBall hz)) (hDm (sphere_subset_closedBall hw)) h)
    · rw [image_comp, hDr, image_image, CutVertex.range_map_curve, image_image]
      exact image_congr fun p _ => hGe p
  have := N.middle.connectedSpace
  let σ : Stage Y 0 k :=
    { side := interior H₁
      node := N
      node_genus := hg
      movable := hN ▸ Relation.ReflTransGen.refl
      surface := N.middle.surface
      connectedSpace := N.middle.connectedSpace
      collar := C
      isSideCollar := hC
      isOrientationPreserving := N.middle.preservesOrientation
      left := x
      right := x
      left_disc := fun i => by
        obtain ⟨D, hD, hDm, hDi, hDr⟩ := hx i
        exact boundsSmoothDiscIn_of_loopDisc hC N.middle.surface.orientation _ hD
          (hcl.symm ▸ hDm) hDi hDr
      right_disc := fun i => by
        obtain ⟨D, hD, hDm, hDi, hDr⟩ := hx i
        have hfix : ∀ p, φ.symm (R (φ (C (p, 0)))) = C (p, 0) := fun p => by
          have hmid : C (p, 0) ∈ H₁ ∩ H₂ := by
            rw [hsplit.inter_eq_frontier_fst, ← hcl, frontier_eq_range hC rfl]
            exact ⟨_, rfl⟩
          rw [hRe hmid, id, φ.symm_apply_apply]
        have hmem : ∀ z ∈ sphere (0 : ℂ) 1, φ.symm (R (φ (D z))) = D z := fun z hz => by
          obtain ⟨p, -, e'⟩ := hDr.le ⟨z, hz, rfl⟩
          rw [← e', hfix]
        have h := boundsSmoothDiscIn_of_loopDisc hC.turn N.middle.surface.orientation
          (x.curve i) (D := φ.symm ∘ R ∘ φ ∘ D)
          (φ.symm.continuous.comp_continuousOn (hR.comp_continuousOn
            (φ.continuous.comp_continuousOn hD)))
          (fun z hz => ?_) (fun z hz w hw e' => hDi hz hw (by
            rw [← hmem z hz, ← hmem w hw]
            exact e')) ?_
        · simpa using h
        · rw [hout]
          show φ (φ.symm (R (φ (D z)))) ∈ PieceSplitting.side k (-1)
          rw [φ.apply_symm_apply]
          exact hRm (hDm hz)
        · simp only [neg_zero]
          rw [← hDr]
          exact image_congr fun z hz => hmem z hz
      curve := Fin.elim0 }
  have hσ : IsPattern k σ.left.curve σ.right.curve :=
    ⟨Finset.univ, Finset.card_fin k, fun _ _ => rfl, fun i hi => absurd (Finset.mem_univ i) hi,
      fun i j hij => x.isCutSystem.1 hij⟩
  obtain ⟨n, τ, hτ, hp⟩ := Stage.exists_of_bends
    (P := fun σ => IsPattern k σ.left.curve σ.right.curve)
    (fun _ _ hl h => Stage.isPattern_of_liftsTo hl h) σ hσ hW
  exact ⟨n, τ, hτ, hp⟩

end HandleCalculus.Standard

end
