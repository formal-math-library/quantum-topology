import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Embedding
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DisjointUnion

/-!
# Decorated cobordisms transported to another bordism and graph

A diffeomorphism of the manifold of a decorated cobordism onto a bordism of the same surfaces,
keeping orientation and parametrised boundary and carrying the graph onto a second one, makes
that bordism with that graph a diffeomorphic decorated cobordism.

## Main definitions

* `Canon.DecoratedCobordism.transport`

## Main results

* `Canon.DecoratedCobordism.omega_transport`
* `Canon.DecoratedCobordism.pathValue_transport_eq_zero`
* `Canon.DecoratedCobordism.isDiffeomorphic_transport`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

section End

variable {W W' : Type} [TopologicalSpace W] [TopologicalSpace W']
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W']
  [IsManifold (collarModel 2) ∞ W] [IsManifold (collarModel 2) ∞ W']
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  {G : EmbeddedRibbonGraph κ Coupon (collarModel 2) W}
  {G' : EmbeddedRibbonGraph κ Coupon (collarModel 2) W'}

/-- An end of a carried arc lies at the carried boundary point as the end before does. -/
theorem IsMarkedEnd.of_carriesStrand {φ : W ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ W'} {face : X → W}
    {face' : X → W'} (hface : MDifferentiable (𝓡 2) (collarModel 2) face)
    (hff : ∀ x, φ (face x) = face' x) {p : TangentBundle (𝓡 2) X} {s : Bool} {c : κ}
    {i : Fin G.numEdges} {b : Fin 2} (hm : IsMarkedEnd G face p s c i b)
    {i' : Fin G'.numEdges} (hcol : G'.edgeColour i' = G.edgeColour i) {h : IntervalReparam}
    {F : ℝ × ℝ → TangentBundle (collarModel 2) W'}
    (hF : EmbeddedRibbonGraph.CarriesStrand φ G G' (Sum.inr i) (Sum.inr i') h.toFun {0, 1} F) :
    IsMarkedEnd G' face' p s c i' b := by
  obtain ⟨hc, hp, hv, a, ha, hb⟩ := hm
  obtain ⟨hcv, -, -, hends, hfix⟩ := hF
  have hb01 : ((b : ℕ) : ℝ) ∈ ({0, 1} : Set ℝ) := by fin_cases b <;> simp
  have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
  have hhb : h.toFun ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
    fin_cases b <;> simp [h.map_zero, h.map_one]
  have hpos : (G'.edge i' ((b : ℕ) : ℝ)).proj = φ (face p.proj) := by
    rw [← hp]
    exact ((hcv _ hbI).trans (congrArg (fun u => G'.curve (Sum.inr i') u) hhb)).symm
  have hD : ∀ w : EuclideanSpace ℝ (Fin 2),
      (differential (𝓡 2) (collarModel 2) face' p.proj w :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      differential (collarModel 2) (collarModel 2) φ (face p.proj)
        (differential (𝓡 2) (collarModel 2) face p.proj w) := fun w => by
    have e := mfderiv_comp p.proj (φ.mdifferentiable (by simp) (face p.proj)) (hface p.proj)
    rw [show (φ : W → W') ∘ face = face' from funext hff] at e
    exact DFunLike.congr_fun e w
  have hcurve : G.curve (Sum.inr i) ((b : ℕ) : ℝ) = face p.proj := hp
  refine ⟨hcol.trans hc, hpos.trans (hff _), fun ⟨w, hw⟩ => hv ?_, ?_⟩
  · have hvel := EmbeddedRibbonGraph.velocity_eq_smul (T := G) (T' := G') (e := Sum.inr i)
      (e' := Sum.inr i') (f := φ) (h.smooth.differentiable (by simp))
      (fun t ht => h.mem_Icc ht) hcv hbI (φ.mdifferentiable (by simp) _)
    rw [hhb, hcurve] at hvel
    refine ⟨deriv h.toFun ((b : ℕ) : ℝ) • w,
      (φ.mfderivToContinuousLinearEquiv (by simp) (face p.proj)).injective ?_⟩
    refine ((hD _).symm.trans ((map_smul (differential (𝓡 2) (collarModel 2) face' p.proj)
      _ w).trans ?_)).trans hvel.symm
    exact congrArg _ hw
  · obtain ⟨a₁, ha₁, hF1⟩ := hfix 1 (right_mem_Icc.2 zero_le_one) _ hb01
    refine ⟨a₁ * a, mul_pos ha₁ ha, ?_⟩
    have h1 := (hends _ hbI).2
    rw [hhb] at h1
    refine h1.symm.trans (hF1.trans ?_)
    rw [(hends _ hbI).1, hcurve, mul_smul]
    refine congrArg (a₁ • ·) ?_
    show differential (collarModel 2) (collarModel 2) φ (face p.proj) (G.edge i ((b : ℕ) : ℝ)).2 = _
    rw [hb]
    exact (map_smul (differential (collarModel 2) (collarModel 2) φ (face p.proj)) a _).trans
      (congrArg (a • ·) (hD _).symm)

/-- Of two graphs, one carried onto the other, corresponding arcs are free at the same ends. -/
theorem EmbeddedRibbonGraph.IsCarriedBy.exists_edgeEquiv
    {φ : W ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ W'} (h : IsCarriedBy φ G G') :
    ∃ eE : Fin G.numEdges ≃ Fin G'.numEdges,
      (∀ i b, (∃ e, G.endpoint (i, b) = Sum.inr e) ↔ ∃ e, G'.endpoint (eE i, b) = Sum.inr e) ∧
      ∀ i, G'.edgeColour (eE i) = G.edgeColour i ∧
        ∃ (ρ : IntervalReparam) (F : ℝ × ℝ → TangentBundle (collarModel 2) W'),
          CarriesStrand φ G G' (Sum.inr i) (Sum.inr (eE i)) ρ.toFun {0, 1} F := by
  obtain ⟨eL, eE, eC, -, hE, -, hc, -, he⟩ := h
  refine ⟨eE, fun i b => ?_, fun i => ⟨hE i, he i⟩⟩
  obtain ⟨ρ, F, hcv, -⟩ := he i
  have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
  have hhb : ρ.toFun ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
    fin_cases b <;> simp [ρ.map_zero, ρ.map_one]
  have hpos : (G'.edge (eE i) ((b : ℕ) : ℝ)).proj = φ (G.edge i ((b : ℕ) : ℝ)).proj :=
    ((hcv _ hbI).trans (congrArg (fun u => G'.curve (Sum.inr (eE i)) u) hhb)).symm
  constructor
  · rintro ⟨e, hfree⟩
    rcases hp : G'.endpoint (eE i, b) with ⟨c, q⟩ | e'
    · obtain ⟨c₀, rfl⟩ := eC.surjective c
      obtain ⟨-, -, hat, -⟩ := G'.attached (eE i) b _ q hp
      obtain ⟨ρc, -, hbij, -, hmap⟩ := hc c₀
      obtain ⟨x, hx, hxq⟩ := hbij.surjOn ((G'.label (eC c₀)).portPoint_mem q)
      refine absurd ⟨x, hx, φ.injective ?_⟩ (G.end_notMem_coupon i b e hfree c₀)
      exact ((hmap x hx).trans (congrArg _ hxq)).trans (hat.symm.trans hpos)
    · exact ⟨e', rfl⟩
  · rintro ⟨e', hfree⟩
    rcases hp : G.endpoint (i, b) with ⟨c₀, q⟩ | e
    · obtain ⟨-, -, hat, -⟩ := G.attached i b c₀ q hp
      obtain ⟨ρc, -, hbij, -, hmap⟩ := hc c₀
      refine absurd ⟨_, hbij.mapsTo ((G.label c₀).portPoint_mem q), ?_⟩
        (G'.end_notMem_coupon (eE i) b e' hfree (eC c₀))
      rw [← hmap _ ((G.label c₀).portPoint_mem q), ← hat, hpos]
    · exact ⟨e, rfl⟩

end End

namespace DecoratedCobordism

variable {R S : DecoratedSurface r} (V : DecoratedCobordism R S)
  {B : Bordism R.surface S.surface}
  {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (collarModel 2) B.carrier}
  {φ : V.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ B.carrier}
  (ho : IsOrientationPreserving V.bordism.orientation B.orientation φ)
  (hin : ∀ x, φ (V.bordism.inFace x) = B.inFace x)
  (hout : ∀ y, φ (V.bordism.outFace y) = B.outFace y)
  (hG : EmbeddedRibbonGraph.IsCarriedBy φ V.graph G)

include hin hout hG in
/-- The free ends of the carried graph are the marked points. -/
theorem exists_endEquiv :
    ∃ ee : Fin G.numEnds ≃ Fin R.numPoints ⊕ Fin S.numPoints,
      ∀ i b e, G.endpoint (i, b) = Sum.inr e → Sum.elim
        (fun p ↦ IsMarkedEnd G B.inFace (R.point p) (R.sign p) (R.colour p) i b ∧
          decide (b = 1) = R.sign p)
        (fun p ↦ IsMarkedEnd G B.outFace (S.point p) (S.sign p) (S.colour p) i b ∧
          decide (b = 0) = S.sign p) (ee e) := by
  obtain ⟨eE, hiff, hE⟩ := hG.exists_edgeEquiv
  have hg : ∀ e' : Fin G.numEnds, ∃ (e : Fin V.graph.numEnds) (i : Fin V.graph.numEdges)
      (b : Fin 2), V.graph.endpoint (i, b) = Sum.inr e ∧
        G.endpoint (eE i, b) = Sum.inr e' := fun e' => by
    obtain ⟨⟨i', b⟩, hib⟩ := G.endpoint.surjective (Sum.inr e')
    obtain ⟨i, rfl⟩ := eE.surjective i'
    obtain ⟨e, he⟩ := (hiff i b).2 ⟨e', hib⟩
    exact ⟨e, i, b, he, hib⟩
  choose g gi gb hgV hgG using hg
  have hbij : Bijective g := by
    refine ⟨fun e₁ e₂ h => ?_, fun e => ?_⟩
    · have := V.graph.endpoint.injective ((hgV e₁).trans ((congrArg Sum.inr h).trans (hgV e₂).symm))
      obtain ⟨h1, h2⟩ := Prod.mk.inj this
      have hp := hgG e₁
      rw [h1, h2, hgG e₂] at hp
      exact Sum.inr_injective hp.symm
    · obtain ⟨⟨i, b⟩, hib⟩ := V.graph.endpoint.surjective (Sum.inr e)
      obtain ⟨e', he'⟩ := (hiff i b).1 ⟨e, hib⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj (G.endpoint.injective ((hgG e').trans he'.symm))
      refine ⟨e', Sum.inr_injective ((hgV e').symm.trans ?_)⟩
      rw [eE.injective h1, h2]
      exact hib
  refine ⟨(Equiv.ofBijective g hbij).trans V.endEquiv, fun i' b e' h => ?_⟩
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (G.endpoint.injective ((hgG e').trans h.symm))
  obtain rfl : i' = eE (gi e') := h1.symm
  obtain ⟨hcol, ρ, F, hF⟩ := hE (gi e')
  have hm := V.isMarkedEnd _ _ _ (hgV e')
  show Sum.elim _ _ (V.endEquiv (g e'))
  revert hm
  rcases V.endEquiv (g e') with p | p <;> rintro ⟨hm, hs⟩
  · exact ⟨hm.of_carriesStrand (V.bordism.contMDiff_inFace.mdifferentiable (by simp)) hin hcol hF,
      hs⟩
  · exact ⟨hm.of_carriesStrand (V.bordism.contMDiff_outFace.mdifferentiable (by simp)) hout hcol hF,
      hs⟩

include hG in
private theorem mem_image_iff (x : V.Carrier) : φ x ∈ G.image ↔ x ∈ V.graph.image := by
  rw [← hG.image_eq]
  exact φ.injective.mem_set_image

/-- The complement of the carried graph goes back into that of the graph. -/
private def pullMap : C(↥G.imageᶜ, V.Complement) :=
  ⟨fun p => ⟨φ.symm p.1, fun h => p.2 (by
      have := (mem_image_iff V hG _).2 h
      rwa [φ.apply_symm_apply] at this)⟩,
    (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩

include hin hout in
private theorem mapsTo_pullMap : MapsTo (pullMap V hG)
    (Subtype.val ⁻¹' (B.inFace '' range R.basePoint ∪ B.outFace '' range S.basePoint))
    (Subtype.val ⁻¹' V.basePoints) := by
  rintro p (⟨x, hx, he⟩ | ⟨y, hy, he⟩)
  · exact .inl ⟨x, hx, φ.injective ((hin x).trans (he.trans (φ.apply_symm_apply _).symm))⟩
  · exact .inr ⟨y, hy, φ.injective ((hout y).trans (he.trans (φ.apply_symm_apply _).symm))⟩

/-- The decorated cobordism on the bordism and graph that a diffeomorphism carries the given one
onto. -/
@[reducible]
def transport : DecoratedCobordism R S where
  bordism := B
  weight := V.weight
  graph := G
  endEquiv := (V.exists_endEquiv hin hout hG).choose
  isMarkedEnd := (V.exists_endEquiv hin hout hG).choose_spec
  image_inter_boundary := by
    have hb : ∀ x, (collarModel 2).IsBoundaryPoint (φ x) ↔ (collarModel 2).IsBoundaryPoint x :=
      fun x => ((φ.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)).symm
    ext q
    obtain ⟨x, rfl⟩ := φ.surjective q
    show φ x ∈ G.image ∧ (collarModel 2).IsBoundaryPoint (φ x) ↔ _
    rw [mem_image_iff V hG, hb, show (x ∈ V.graph.image ∧ (collarModel 2).IsBoundaryPoint x) ↔ _
      from Set.ext_iff.1 V.image_inter_boundary x, mem_union, mem_union, mem_image, mem_image,
      mem_image, mem_image]
    refine or_congr (exists_congr fun y => and_congr_right fun _ => ?_)
      (exists_congr fun y => and_congr_right fun _ => ?_)
    · exact ⟨fun e => (hin y).symm.trans (congrArg φ e), fun e =>
        φ.injective ((hin y).trans e)⟩
    · exact ⟨fun e => (hout y).symm.trans (congrArg φ e), fun e =>
        φ.injective ((hout y).trans e)⟩
  omega := RelativeCohomologyOne.map (pullMap V hG) (mapsTo_pullMap V hin hout hG) V.omega
  omega_inFace f h hf := by
    rw [RelativeCohomologyOne.map_map]
    exact V.omega_inFace _ _ fun x => φ.injective
      ((φ.apply_symm_apply _).trans ((hf x).trans (hin x).symm))
  omega_outFace f h hf := by
    rw [RelativeCohomologyOne.map_map]
    exact V.omega_outFace _ _ fun y => φ.injective
      ((φ.apply_symm_apply _).trans ((hf y).trans (hout y).symm))
  omega_meridian e γ hγ := by
    obtain ⟨e', ρ, hρ, hρc, hD, hcol, hcur⟩ := hG.symm.exists_strand e
    rw [RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_loopHomologyClass, ← hcol]
    refine V.omega_meridian e' _ (hγ.map_isLocalDiffeomorph φ.symm.isLocalDiffeomorph
      φ.symm.injective ho.symm_diffeomorph (fun x => ?_) hρ hρc hD hcur fun w => rfl)
    rw [← mem_image_iff V hG, φ.apply_symm_apply]
  admissible x hx := by
    obtain ⟨y, rfl⟩ := φ.surjective x
    have hcc : φ '' connectedComponent y ⊆ connectedComponent (φ y) :=
      φ.continuous.image_connectedComponent_subset y
    rcases V.admissible y (disjoint_left.2 fun q hq ⟨a, ha⟩ => disjoint_left.1 hx
      (hcc ⟨q, hq, rfl⟩) ⟨a, ((congrArg φ ha).symm.trans (hin a)).symm⟩) with
      ⟨e, hP, he⟩ | ⟨γ, hγ, hm⟩
    · obtain ⟨e', ρ, -, -, hD, hcol, hcur⟩ := hG.exists_strand e
      have h0 : (0 : ℝ) ∈ V.graph.domain e := by
        rcases e with e | e
        · trivial
        · exact left_mem_Icc.2 zero_le_one
      have h0' : (0 : ℝ) ∈ G.domain e' := by
        rcases e' with e' | e'
        · trivial
        · exact left_mem_Icc.2 zero_le_one
      have hpre : IsPreconnected (G.domain e') := by
        rcases e' with e' | e'
        · exact isPreconnected_univ
        · exact isPreconnected_Icc
      refine .inl ⟨e', hcol ▸ hP, ?_⟩
      show G.curve e' 0 ∈ connectedComponent (φ y)
      rw [connectedComponent_eq (hcc ⟨_, he, rfl⟩)]
      show (G.curve e' 0) ∈ connectedComponent (φ (V.graph.curve e 0))
      rw [hcur 0 h0]
      exact (hpre.image _ fun t ht =>
        (G.mdifferentiableWithinAt_curve e' ht).continuousWithinAt).subset_connectedComponent
          ⟨ρ 0, hD h0, rfl⟩ ⟨0, h0', rfl⟩
    · let γ' : C(Circle, ↥G.imageᶜ) := ⟨fun w => ⟨φ (γ w).1, fun h =>
          (γ w).2 ((mem_image_iff V hG _).1 h)⟩,
        (φ.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩
      refine .inr ⟨γ', hcc ⟨_, hγ, rfl⟩, fun m => ?_⟩
      rw [RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_loopHomologyClass,
        show (pullMap V hG).comp γ' = γ from
          ContinuousMap.ext fun w => Subtype.ext (φ.symm_apply_apply _)]
      exact hm m

/-- The class of a transport is the class before, pulled back along any map of the complements
over the inverse diffeomorphism. -/
theorem omega_transport (g : C((V.transport ho hin hout hG).Complement, V.Complement))
    (h : MapsTo g (Subtype.val ⁻¹' (V.transport ho hin hout hG).basePoints)
      (Subtype.val ⁻¹' V.basePoints)) (hg : ∀ p, φ (g p).1 = p.1) :
    (V.transport ho hin hout hG).omega = RelativeCohomologyOne.map g h V.omega :=
  RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p =>
    Subtype.ext (φ.injective ((φ.apply_symm_apply _).trans (hg p).symm))) _ _ _

/-- Where the class vanished on paths between base points, that of a transport does. -/
theorem pathValue_transport_eq_zero {s : Set V.Carrier}
    (h : ∀ (p q : V.Complement) (γ : Path p q) (hp : p.1 ∈ V.basePoints) (hq : q.1 ∈ V.basePoints),
      (∀ t, (γ t).1 ∈ s) → RelativeCohomologyOne.pathValue γ hp hq V.omega = 0)
    {p q : (V.transport ho hin hout hG).Complement} (γ : Path p q)
    (hp : p.1 ∈ (V.transport ho hin hout hG).basePoints)
    (hq : q.1 ∈ (V.transport ho hin hout hG).basePoints) (hs : ∀ t, φ.symm (γ t).1 ∈ s) :
    RelativeCohomologyOne.pathValue γ hp hq (V.transport ho hin hout hG).omega = 0 :=
  (RelativeCohomologyOne.pathValue_map (pullMap V hG) (mapsTo_pullMap V hin hout hG) γ hp hq
    V.omega).trans (h _ _ _ (mapsTo_pullMap V hin hout hG hp) (mapsTo_pullMap V hin hout hG hq) hs)

/-- A decorated cobordism is diffeomorphic to its transports. -/
theorem isDiffeomorphic_transport : V.IsDiffeomorphic (V.transport ho hin hout hG) := by
  refine ⟨rfl, φ, ho, hin, hout, hG, ?_⟩
  let f : C(V.Complement, ↥G.imageᶜ) := ⟨fun p => ⟨φ p.1, fun h =>
      p.2 ((mem_image_iff V hG _).1 h)⟩,
    (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨f, ?_, fun p => rfl, ?_⟩
  · rintro p (⟨x, hx, he⟩ | ⟨y, hy, he⟩)
    · exact .inl ⟨x, hx, (hin x).symm.trans (congrArg φ he)⟩
    · exact .inr ⟨y, hy, (hout y).symm.trans (congrArg φ he)⟩
  · show RelativeCohomologyOne.map _ _ (RelativeCohomologyOne.map _ _ V.omega) = V.omega
    exact (RelativeCohomologyOne.map_map _ _ _ _ _).trans
      ((RelativeCohomologyOne.map_congr (g := ContinuousMap.id _) (ContinuousMap.ext fun p =>
        Subtype.ext (φ.symm_apply_apply _)) _ (mapsTo_id _) _).trans
          (RelativeCohomologyOne.map_id _))

end DecoratedCobordism

end Canon

end
