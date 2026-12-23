import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GraphSum
import Canon.Other.Proofs.TQFT.NonSemisimple.CobordismCategory

/-!
# Disjoint unions of decorated cobordisms exist

The disjoint union of two decorated cobordisms has the union of the bordisms, the two graphs side
by side and the class that restricts to the two given ones; the weights add up.

## Main result

* `Canon.DecoratedCobordism.isDisjointUnion_disjointSum`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace RelativeCohomologyOne

variable {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] {A : Type} [AddCommGroup A] {s : Set X} {t : Set Y} {s' : Set X'}
  {t' : Set Y'}

/-- Equal maps induce equal maps on relative classes. -/
lemma map_congr {f g : C(X, X')} (e : f = g) (hf : MapsTo f s s') (hg : MapsTo g s s')
    (c : RelativeCohomologyOne X' A s') : map f hf c = map g hg c := by
  subst e
  rfl

/-- A map of disjoint unions that is the sum of two maps pulls a class back part by part. -/
lemma map_sumMap (f : C(X, X')) (hf : MapsTo f s s') (g : C(Y, Y')) (hg : MapsTo g t t')
    (h : MapsTo (⟨Sum.map f g, f.continuous.sumMap g.continuous⟩ : C(X ⊕ Y, X' ⊕ Y'))
      (Sum.elim (· ∈ s) (· ∈ t)) (Sum.elim (· ∈ s') (· ∈ t')))
    (c : RelativeCohomologyOne X' A s') (d : RelativeCohomologyOne Y' A t') :
    map _ h (sum c d) = sum (map f hf c) (map g hg d) := by
  obtain ⟨c, rfl⟩ := mk_surjective c
  obtain ⟨d, rfl⟩ := mk_surjective d
  refine congrArg mk (Subtype.ext (funext fun σ ↦ ?_))
  rcases exists_comp_eq σ with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
  · exact (sumCochain_inl c.1 d.1 (f.comp τ)).trans
      (sumCochain_inl (cochainPullback f 1 c.1) (cochainPullback g 1 d.1) τ).symm
  · exact (sumCochain_inr c.1 d.1 (g.comp τ)).trans
      (sumCochain_inr (cochainPullback f 1 c.1) (cochainPullback g 1 d.1) τ).symm

end RelativeCohomologyOne

namespace Bordism

variable {d : ℕ} {X Y X' Y' : ClosedOrientedManifold d} (W : Bordism X Y) (W' : Bordism X' Y')

lemma contMDiff_inFace : ContMDiff (𝓡 d) (collarModel d) ∞ W.inFace :=
  W.isLocalDiffeomorph_inCollar.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

lemma contMDiff_outFace : ContMDiff (𝓡 d) (collarModel d) ∞ W.outFace :=
  W.isLocalDiffeomorph_outCollar.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

end Bordism

variable {d : ℕ} {X X' : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [TopologicalSpace X']
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) X']
  {W W' : Type} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
  [TopologicalSpace W']
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W']

/-- The differential of a map of disjoint unions at a point of the first part. -/
lemma differential_of_comp_inl {F : X ⊕ X' → W ⊕ W'} {f : X → W}
    (hF : MDifferentiable (𝓡 d) (collarModel d) F) (hf : MDifferentiable (𝓡 d) (collarModel d) f)
    (h : F ∘ Sum.inl = Sum.inl ∘ f) (x : X) (v : EuclideanSpace ℝ (Fin d)) :
    differential (𝓡 d) (collarModel d) F (Sum.inl x) v =
      differential (𝓡 d) (collarModel d) f x v := by
  have h1 := mfderiv_comp x (hF (Sum.inl x))
    (mdifferentiableAt_inl (I := 𝓡 d) (M' := X') x)
  have h2 := mfderiv_comp x (mdifferentiableAt_inl (I := collarModel d) (M' := W') (f x)) (hf x)
  rw [h, h2, mfderiv_sumInl (q := x) (p := Sum.inl x),
    mfderiv_sumInl (q := f x) (p := Sum.inl (f x))] at h1
  exact (DFunLike.congr_fun h1 v).symm

/-- The differential of a map of disjoint unions at a point of the second part. -/
lemma differential_of_comp_inr {F : X ⊕ X' → W ⊕ W'} {g : X' → W'}
    (hF : MDifferentiable (𝓡 d) (collarModel d) F) (hg : MDifferentiable (𝓡 d) (collarModel d) g)
    (h : F ∘ Sum.inr = Sum.inr ∘ g) (x : X') (v : EuclideanSpace ℝ (Fin d)) :
    differential (𝓡 d) (collarModel d) F (Sum.inr x) v =
      differential (𝓡 d) (collarModel d) g x v := by
  have h1 := mfderiv_comp x (hF (Sum.inr x))
    (mdifferentiableAt_inr (I := 𝓡 d) (M := X) x)
  have h2 := mfderiv_comp x (mdifferentiableAt_inr (I := collarModel d) (M := W) (g x)) (hg x)
  rw [h, h2, mfderiv_sumInr (q' := x), mfderiv_sumInr (q' := g x)] at h1
  exact (DFunLike.congr_fun h1 v).symm

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T S' T' : DecoratedSurface r}
  (M : DecoratedCobordism S T) (N : DecoratedCobordism S' T')

/-- The graphs of two cobordisms side by side. -/
abbrev sumGraph : EmbeddedRibbonGraph (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) (collarModel 2) (M.Carrier ⊕ N.Carrier) :=
  M.graph.disjointSum N.graph

/-- The complement of two graphs side by side as the union of the complements. -/
def complementSplit :
    C(↥(M.sumGraph N).imageᶜ, M.Complement ⊕ N.Complement) where
  toFun q :=
    match q with
    | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, fun h ↦ hx (by
        rw [EmbeddedRibbonGraph.image_disjointSum]; exact Or.inl ⟨x, h, rfl⟩)⟩
    | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, fun h ↦ hy (by
        rw [EmbeddedRibbonGraph.image_disjointSum]; exact Or.inr ⟨y, h, rfl⟩)⟩
  continuous_toFun := by
    refine continuous_def.2 fun U hU ↦ ?_
    obtain ⟨V, hV, hV₁⟩ := isOpen_induced_iff.1 (isOpen_sum_iff.1 hU).1
    obtain ⟨V', hV', hV₂⟩ := isOpen_induced_iff.1 (isOpen_sum_iff.1 hU).2
    refine isOpen_induced_iff.2 ⟨Sum.inl '' V ∪ Sum.inr '' V',
      (isOpenMap_inl V hV).union (isOpenMap_inr V' hV'), Set.ext fun q ↦ ?_⟩
    obtain ⟨x | x, h⟩ := q
    · refine Iff.trans ?_ (Set.ext_iff.1 hV₁ ⟨x, fun hx ↦ h (by
        rw [EmbeddedRibbonGraph.image_disjointSum]; exact Or.inl ⟨x, hx, rfl⟩)⟩)
      simp
    · refine Iff.trans ?_ (Set.ext_iff.1 hV₂ ⟨x, fun hx ↦ h (by
        rw [EmbeddedRibbonGraph.image_disjointSum]; exact Or.inr ⟨x, hx, rfl⟩)⟩)
      simp

lemma map_complementSplit (q : ↥(M.sumGraph N).imageᶜ) :
    Sum.map Subtype.val Subtype.val (M.complementSplit N q) = q.1 := by
  rcases q with ⟨x | x, h⟩ <;> rfl

/-- The first complement inside the complement of the union. -/
def complementInl : C(M.Complement, ↥(M.sumGraph N).imageᶜ) :=
  ⟨fun p ↦ ⟨Sum.inl p.1, fun h ↦ by
      rw [EmbeddedRibbonGraph.image_disjointSum] at h
      rcases h with ⟨x, hx, e⟩ | ⟨x, -, e⟩
      exacts [p.2 (Sum.inl_injective e ▸ hx), Sum.inr_ne_inl e]⟩,
    (continuous_inl.comp continuous_subtype_val).subtype_mk _⟩

/-- The second complement inside the complement of the union. -/
def complementInr : C(N.Complement, ↥(M.sumGraph N).imageᶜ) :=
  ⟨fun p ↦ ⟨Sum.inr p.1, fun h ↦ by
      rw [EmbeddedRibbonGraph.image_disjointSum] at h
      rcases h with ⟨x, -, e⟩ | ⟨x, hx, e⟩
      exacts [Sum.inl_ne_inr e, p.2 (Sum.inr_injective e ▸ hx)]⟩,
    (continuous_inr.comp continuous_subtype_val).subtype_mk _⟩

/-- The base points of a disjoint union. -/
abbrev sumBase : Set (M.Carrier ⊕ N.Carrier) :=
  (M.bordism.sum N.bordism).inFace '' range (S.disjointUnion S').basePoint ∪
    (M.bordism.sum N.bordism).outFace '' range (T.disjointUnion T').basePoint

lemma inl_mem_sumBase {x : M.Carrier} :
    (Sum.inl x : M.Carrier ⊕ N.Carrier) ∈ M.sumBase N ↔ x ∈ M.basePoints := by
  constructor
  · rintro (⟨p, ⟨i, rfl⟩, e⟩ | ⟨p, ⟨i, rfl⟩, e⟩)
    all_goals
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      simp only [DecoratedSurface.disjointUnion, DecoratedSurface.sumBasePoint, Function.comp,
        Equiv.symm_apply_apply] at e
      rcases i with i | i
    · exact Or.inl ⟨_, ⟨i, rfl⟩, Sum.inl_injective e⟩
    · exact absurd e Sum.inr_ne_inl
    · exact Or.inr ⟨_, ⟨i, rfl⟩, Sum.inl_injective e⟩
    · exact absurd e Sum.inr_ne_inl
  · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · exact Or.inl ⟨Sum.inl (S.basePoint i), ⟨finSumFinEquiv (Sum.inl i),
        congrArg (Sum.map S.basePoint S'.basePoint) (finSumFinEquiv.symm_apply_apply _)⟩, rfl⟩
    · exact Or.inr ⟨Sum.inl (T.basePoint i), ⟨finSumFinEquiv (Sum.inl i),
        congrArg (Sum.map T.basePoint T'.basePoint) (finSumFinEquiv.symm_apply_apply _)⟩, rfl⟩

lemma inr_mem_sumBase {x : N.Carrier} :
    (Sum.inr x : M.Carrier ⊕ N.Carrier) ∈ M.sumBase N ↔ x ∈ N.basePoints := by
  constructor
  · rintro (⟨p, ⟨i, rfl⟩, e⟩ | ⟨p, ⟨i, rfl⟩, e⟩)
    all_goals
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      simp only [DecoratedSurface.disjointUnion, DecoratedSurface.sumBasePoint, Function.comp,
        Equiv.symm_apply_apply] at e
      rcases i with i | i
    · exact absurd e Sum.inl_ne_inr
    · exact Or.inl ⟨_, ⟨i, rfl⟩, Sum.inr_injective e⟩
    · exact absurd e Sum.inl_ne_inr
    · exact Or.inr ⟨_, ⟨i, rfl⟩, Sum.inr_injective e⟩
  · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · exact Or.inl ⟨Sum.inr (S'.basePoint i), ⟨finSumFinEquiv (Sum.inr i),
        congrArg (Sum.map S.basePoint S'.basePoint) (finSumFinEquiv.symm_apply_apply _)⟩, rfl⟩
    · exact Or.inr ⟨Sum.inr (T'.basePoint i), ⟨finSumFinEquiv (Sum.inr i),
        congrArg (Sum.map T.basePoint T'.basePoint) (finSumFinEquiv.symm_apply_apply _)⟩, rfl⟩

lemma mapsTo_complementSplit : MapsTo (M.complementSplit N) (Subtype.val ⁻¹' M.sumBase N)
    (Sum.elim (· ∈ Subtype.val ⁻¹' M.basePoints) (· ∈ Subtype.val ⁻¹' N.basePoints)) := by
  rintro ⟨x | x, hx⟩ h
  exacts [(M.inl_mem_sumBase N).1 h, (M.inr_mem_sumBase N).1 h]

/-- The class of a disjoint union of decorated cobordisms. -/
def sumClass : RelativeCohomologyOne ↥(M.sumGraph N).imageᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Subtype.val ⁻¹' M.sumBase N) :=
  RelativeCohomologyOne.map (M.complementSplit N) (M.mapsTo_complementSplit N)
    (RelativeCohomologyOne.sum M.omega N.omega)

lemma map_complementInl_sumClass :
    RelativeCohomologyOne.map (M.complementInl N)
      (fun _ h ↦ (M.inl_mem_sumBase N).2 h) (M.sumClass N) = M.omega := by
  refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_
  exact RelativeCohomologyOne.map_inl_sum M.omega N.omega

lemma map_complementInr_sumClass :
    RelativeCohomologyOne.map (M.complementInr N)
      (fun _ h ↦ (M.inr_mem_sumBase N).2 h) (M.sumClass N) = N.omega := by
  refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_
  exact RelativeCohomologyOne.map_inr_sum M.omega N.omega

/-- The class of a union restricts to a disjoint union of surfaces as the classes of the parts do
to the parts. -/
lemma map_sumClass_face (S₁ S₂ : DecoratedSurface r) (a : C(S₁.Punctured, M.Complement))
    (ha : MapsTo a S₁.baseSet (Subtype.val ⁻¹' M.basePoints))
    (b : C(S₂.Punctured, N.Complement))
    (hb : MapsTo b S₂.baseSet (Subtype.val ⁻¹' N.basePoints))
    (f : C((S₁.disjointUnion S₂).Punctured, ↥(M.sumGraph N).imageᶜ))
    (h : MapsTo f (S₁.disjointUnion S₂).baseSet (Subtype.val ⁻¹' M.sumBase N))
    (hf : ∀ q, (f q).1 = Sum.map (fun p ↦ (a p).1) (fun p ↦ (b p).1) (S₁.puncturedSplit S₂ q))
    (hA : RelativeCohomologyOne.map a ha M.omega = S₁.omega)
    (hB : RelativeCohomologyOne.map b hb N.omega = S₂.omega) :
    RelativeCohomologyOne.map f h (M.sumClass N) = (S₁.disjointUnion S₂).omega := by
  show _ = S₁.sumOmega S₂
  refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_
  rw [DecoratedSurface.sumOmega, ← hA, ← hB,
    ← RelativeCohomologyOne.map_sumMap a ha b hb (by
      rintro (x | x) hx
      exacts [ha hx, hb hx])]
  refine Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm
  refine RelativeCohomologyOne.map_congr (ContinuousMap.ext fun q ↦ ?_) _ _ _
  have hinj : Injective (Sum.map (Subtype.val : M.Complement → M.Carrier)
      (Subtype.val : N.Complement → N.Carrier)) :=
    Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩
  refine hinj ((M.map_complementSplit N (f q)).trans ((hf q).trans ?_))
  exact (Sum.map_map _ _ _ _ _).symm

/-- The free ends of two graphs side by side as the marked points. -/
def sumEndEquiv : Fin (M.sumGraph N).numEnds ≃
    Fin (S.disjointUnion S').numPoints ⊕ Fin (T.disjointUnion T').numPoints :=
  finSumFinEquiv.symm.trans ((M.endEquiv.sumCongr N.endEquiv).trans
    ((Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)))

lemma isMarkedEnd_inl {X : DecoratedSurface r} (X' : DecoratedSurface r)
    {F : X.surface.carrier ⊕ X'.surface.carrier → M.Carrier ⊕ N.Carrier}
    {f : X.surface.carrier → M.Carrier} (hF : MDifferentiable (𝓡 2) (collarModel 2) F)
    (hf : MDifferentiable (𝓡 2) (collarModel 2) f) (h : F ∘ Sum.inl = Sum.inl ∘ f)
    (p : Fin X.numPoints) (i : Fin M.graph.numEdges) (b : Fin 2)
    (hp : IsMarkedEnd M.graph f (X.point p) (X.sign p) (X.colour p) i b) :
    IsMarkedEnd (M.sumGraph N) F (X.sumPoint X' (finSumFinEquiv (Sum.inl p)))
      (Sum.elim X.sign X'.sign (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl p))))
      (Sum.elim X.colour X'.colour (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl p))))
      (finSumFinEquiv (Sum.inl i)) b := by
  rw [Equiv.symm_apply_apply]
  obtain ⟨hc, hpt, hv, a, ha, hn⟩ := hp
  have hq : X.sumPoint X' (finSumFinEquiv (Sum.inl p)) =
      ⟨Sum.inl (X.point p).proj, (X.point p).2⟩ := by
    unfold DecoratedSurface.sumPoint
    rw [Equiv.symm_apply_apply]
  have he : (M.sumGraph N).edge (finSumFinEquiv (Sum.inl i)) =
      (M.graph.mapInl (M' := N.Carrier)).edge i :=
    congrArg (Sum.elim (M.graph.mapInl (M' := N.Carrier)).edge N.graph.mapInr.edge)
      (finSumFinEquiv.symm_apply_apply _)
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
  have hd : ∀ v, differential (𝓡 2) (collarModel 2) F (Sum.inl (X.point p).proj) v =
      differential (𝓡 2) (collarModel 2) f (X.point p).proj v :=
    differential_of_comp_inl hF hf h (X.point p).proj
  refine ⟨(congrArg (Sum.elim M.graph.edgeColour N.graph.edgeColour)
    (finSumFinEquiv.symm_apply_apply _)).trans hc, ?_, ?_, a, ha, ?_⟩
  · rw [he, hq]
    exact (congrArg Sum.inl hpt).trans (congrFun h _).symm
  · rw [hq, M.graph.velocity_of_band (e := Sum.inr (finSumFinEquiv (Sum.inl i))) (e₁ := Sum.inr i)
      N.graph he rfl hb,
      mfderiv_sumInl (q := M.graph.curve (Sum.inr i) ((b : ℕ) : ℝ))
        (p := Sum.inl (M.graph.curve (Sum.inr i) ((b : ℕ) : ℝ)))]
    rintro ⟨v, hv'⟩
    exact hv ⟨v, (hd v).symm.trans hv'⟩
  · rw [he, hq]
    show mfderiv (collarModel 2) (collarModel 2) (@Sum.inl M.Carrier N.Carrier) _
      (M.graph.edge i _).2 = _
    rw [mfderiv_sumInl (q := (M.graph.edge i ((b : ℕ) : ℝ)).proj)
      (p := Sum.inl (M.graph.edge i ((b : ℕ) : ℝ)).proj)]
    exact hn.trans (congrArg (a • ·) (hd _).symm)

lemma isMarkedEnd_inr {X' : DecoratedSurface r} (X : DecoratedSurface r)
    {F : X.surface.carrier ⊕ X'.surface.carrier → M.Carrier ⊕ N.Carrier}
    {f : X'.surface.carrier → N.Carrier} (hF : MDifferentiable (𝓡 2) (collarModel 2) F)
    (hf : MDifferentiable (𝓡 2) (collarModel 2) f) (h : F ∘ Sum.inr = Sum.inr ∘ f)
    (p : Fin X'.numPoints) (i : Fin N.graph.numEdges) (b : Fin 2)
    (hp : IsMarkedEnd N.graph f (X'.point p) (X'.sign p) (X'.colour p) i b) :
    IsMarkedEnd (M.sumGraph N) F (X.sumPoint X' (finSumFinEquiv (Sum.inr p)))
      (Sum.elim X.sign X'.sign (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr p))))
      (Sum.elim X.colour X'.colour (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr p))))
      (finSumFinEquiv (Sum.inr i)) b := by
  rw [Equiv.symm_apply_apply]
  obtain ⟨hc, hpt, hv, a, ha, hn⟩ := hp
  have hq : X.sumPoint X' (finSumFinEquiv (Sum.inr p)) =
      ⟨Sum.inr (X'.point p).proj, (X'.point p).2⟩ := by
    unfold DecoratedSurface.sumPoint
    rw [Equiv.symm_apply_apply]
  have he : (M.sumGraph N).edge (finSumFinEquiv (Sum.inr i)) =
      (N.graph.mapInr (M := M.Carrier)).edge i :=
    congrArg (Sum.elim (M.graph.mapInl (M' := N.Carrier)).edge N.graph.mapInr.edge)
      (finSumFinEquiv.symm_apply_apply _)
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
  have hd : ∀ v, differential (𝓡 2) (collarModel 2) F (Sum.inr (X'.point p).proj) v =
      differential (𝓡 2) (collarModel 2) f (X'.point p).proj v :=
    differential_of_comp_inr hF hf h (X'.point p).proj
  refine ⟨(congrArg (Sum.elim M.graph.edgeColour N.graph.edgeColour)
    (finSumFinEquiv.symm_apply_apply _)).trans hc, ?_, ?_, a, ha, ?_⟩
  · rw [he, hq]
    exact (congrArg Sum.inr hpt).trans (congrFun h _).symm
  · rw [hq, M.graph.velocity_of_band_inr (e := Sum.inr (finSumFinEquiv (Sum.inr i)))
      (e₂ := Sum.inr i) N.graph he rfl hb,
      mfderiv_sumInr (q' := N.graph.curve (Sum.inr i) _)]
    rintro ⟨v, hv'⟩
    exact hv ⟨v, (hd v).symm.trans hv'⟩
  · rw [he, hq]
    show mfderiv (collarModel 2) (collarModel 2) (@Sum.inr M.Carrier N.Carrier) _
      (N.graph.edge i _).2 = _
    rw [mfderiv_sumInr (q' := (N.graph.edge i ((b : ℕ) : ℝ)).proj)]
    exact hn.trans (congrArg (a • ·) (hd _).symm)

lemma isMarkedEnd_sum (i : Fin (M.sumGraph N).numEdges) (b : Fin 2)
    (e : Fin (M.sumGraph N).numEnds) (h : (M.sumGraph N).endpoint (i, b) = Sum.inr e) :
    Sum.elim
      (fun p ↦ IsMarkedEnd (M.sumGraph N) (fun x : (S.disjointUnion S').surface.carrier ↦
          show M.Carrier ⊕ N.Carrier from (M.bordism.sum N.bordism).inFace x)
        ((S.disjointUnion S').point p) ((S.disjointUnion S').sign p)
        ((S.disjointUnion S').colour p) i b ∧ decide (b = 1) = (S.disjointUnion S').sign p)
      (fun p ↦ IsMarkedEnd (M.sumGraph N) (fun x : (T.disjointUnion T').surface.carrier ↦
          show M.Carrier ⊕ N.Carrier from (M.bordism.sum N.bordism).outFace x)
        ((T.disjointUnion T').point p) ((T.disjointUnion T').sign p)
        ((T.disjointUnion T').colour p) i b ∧ decide (b = 0) = (T.disjointUnion T').sign p)
      (M.sumEndEquiv N e) := by
  have hq := EmbeddedRibbonGraph.unionEndpoint_eq_inr _ _ h
  obtain ⟨e, rfl⟩ := finSumFinEquiv.surjective e
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  simp only [Equiv.symm_apply_apply] at hq
  have hin : MDifferentiable (𝓡 2) (collarModel 2)
      (fun x : S.surface.carrier ⊕ S'.surface.carrier ↦
      show M.Carrier ⊕ N.Carrier from (M.bordism.sum N.bordism).inFace x) :=
    ((ContMDiff.sumElim (n := (∞ : ℕ∞ω)) (ContMDiff.inl.comp M.bordism.contMDiff_inFace)
      (ContMDiff.inr.comp N.bordism.contMDiff_inFace)).congr
        (by rintro (x | x) <;> rfl)).mdifferentiable (by simp)
  have hout : MDifferentiable (𝓡 2) (collarModel 2)
      (fun x : T.surface.carrier ⊕ T'.surface.carrier ↦
      show M.Carrier ⊕ N.Carrier from (M.bordism.sum N.bordism).outFace x) :=
    ((ContMDiff.sumElim (n := (∞ : ℕ∞ω)) (ContMDiff.inl.comp M.bordism.contMDiff_outFace)
      (ContMDiff.inr.comp N.bordism.contMDiff_outFace)).congr
        (by rintro (x | x) <;> rfl)).mdifferentiable (by simp)
  have hs : ∀ (X X' : DecoratedSurface r) (j : Fin X.numPoints ⊕ Fin X'.numPoints),
      (X.disjointUnion X').sign (finSumFinEquiv j) = Sum.elim X.sign X'.sign j :=
    fun X X' j ↦ congrArg (Sum.elim X.sign X'.sign) (finSumFinEquiv.symm_apply_apply j)
  rcases i with i | i <;> rcases e with e | e
  · have hM := M.isMarkedEnd i b e (Sum.inl_injective hq)
    have hE : M.sumEndEquiv N (finSumFinEquiv (Sum.inl e)) =
        Sum.map (fun p ↦ finSumFinEquiv (Sum.inl p)) (fun p ↦ finSumFinEquiv (Sum.inl p))
          (M.endEquiv e) := by
      refine (congrArg ((M.endEquiv.sumCongr N.endEquiv).trans ((Equiv.sumSumSumComm _ _ _ _).trans
        (finSumFinEquiv.sumCongr finSumFinEquiv)))
          (finSumFinEquiv.symm_apply_apply (Sum.inl e))).trans ?_
      show Sum.map finSumFinEquiv finSumFinEquiv
        (Equiv.sumSumSumComm _ _ _ _ (Sum.inl (M.endEquiv e))) = _
      rcases M.endEquiv e with p | p <;> rfl
    rcases he : M.endEquiv e with p | p <;> rw [he] at hM hE <;> refine (congrArg _ hE).mpr ?_
    · exact ⟨M.isMarkedEnd_inl N S' hin (M.bordism.contMDiff_inFace.mdifferentiable (by simp))
        rfl p i b hM.1, hM.2.trans (hs S S' (Sum.inl p)).symm⟩
    · exact ⟨M.isMarkedEnd_inl N T' hout (M.bordism.contMDiff_outFace.mdifferentiable (by simp))
        rfl p i b hM.1, hM.2.trans (hs T T' (Sum.inl p)).symm⟩
  · exact absurd hq Sum.inl_ne_inr
  · exact absurd hq Sum.inr_ne_inl
  · have hN := N.isMarkedEnd i b e (Sum.inr_injective hq)
    have hE : M.sumEndEquiv N (finSumFinEquiv (Sum.inr e)) =
        Sum.map (fun p ↦ finSumFinEquiv (Sum.inr p)) (fun p ↦ finSumFinEquiv (Sum.inr p))
          (N.endEquiv e) := by
      refine (congrArg ((M.endEquiv.sumCongr N.endEquiv).trans ((Equiv.sumSumSumComm _ _ _ _).trans
        (finSumFinEquiv.sumCongr finSumFinEquiv)))
          (finSumFinEquiv.symm_apply_apply (Sum.inr e))).trans ?_
      show Sum.map finSumFinEquiv finSumFinEquiv
        (Equiv.sumSumSumComm _ _ _ _ (Sum.inr (N.endEquiv e))) = _
      rcases N.endEquiv e with p | p <;> rfl
    rcases he : N.endEquiv e with p | p <;> rw [he] at hN hE <;> refine (congrArg _ hE).mpr ?_
    · exact ⟨M.isMarkedEnd_inr N S hin (N.bordism.contMDiff_inFace.mdifferentiable (by simp))
        rfl p i b hN.1, hN.2.trans (hs S S' (Sum.inr p)).symm⟩
    · exact ⟨M.isMarkedEnd_inr N T hout (N.bordism.contMDiff_outFace.mdifferentiable (by simp))
        rfl p i b hN.1, hN.2.trans (hs T T' (Sum.inr p)).symm⟩

lemma image_inter_boundary_sum :
    (M.sumGraph N).image ∩ (collarModel 2).boundary (M.Carrier ⊕ N.Carrier) =
      (M.bordism.sum N.bordism).inFace '' (S.disjointUnion S').points ∪
        (M.bordism.sum N.bordism).outFace '' (T.disjointUnion T').points := by
  rw [EmbeddedRibbonGraph.image_disjointSum, ModelWithCorners.boundary_disjointUnion]
  ext z
  rcases z with x | x
  · have h := Set.ext_iff.1 M.image_inter_boundary x
    constructor
    · rintro ⟨hz, hz'⟩
      have hy : x ∈ M.graph.image := by
        rcases hz with ⟨y, hy, e⟩ | ⟨_, _, e⟩
        exacts [Sum.inl_injective e ▸ hy, absurd e Sum.inr_ne_inl]
      have hy' : x ∈ (collarModel 2).boundary M.Carrier := by
        rcases hz' with ⟨y, hy, e⟩ | ⟨_, _, e⟩
        exacts [Sum.inl_injective e ▸ hy, absurd e Sum.inr_ne_inl]
      rcases h.1 ⟨hy, hy'⟩ with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact Or.inl ⟨Sum.inl q, (S.mem_range_sumPoint S' (x := Sum.inl q)).2 hq, rfl⟩
      · exact Or.inr ⟨Sum.inl q, (T.mem_range_sumPoint T' (x := Sum.inl q)).2 hq, rfl⟩
    · rintro (⟨q | q, hq, e⟩ | ⟨q | q, hq, e⟩)
      · obtain ⟨h1, h2⟩ := h.2 (Or.inl ⟨q, (S.mem_range_sumPoint S' (x := Sum.inl q)).1 hq,
          Sum.inl_injective e⟩)
        exact ⟨Or.inl ⟨x, h1, rfl⟩, Or.inl ⟨x, h2, rfl⟩⟩
      · exact absurd e Sum.inr_ne_inl
      · obtain ⟨h1, h2⟩ := h.2 (Or.inr ⟨q, (T.mem_range_sumPoint T' (x := Sum.inl q)).1 hq,
          Sum.inl_injective e⟩)
        exact ⟨Or.inl ⟨x, h1, rfl⟩, Or.inl ⟨x, h2, rfl⟩⟩
      · exact absurd e Sum.inr_ne_inl
  · have h := Set.ext_iff.1 N.image_inter_boundary x
    constructor
    · rintro ⟨hz, hz'⟩
      have hy : x ∈ N.graph.image := by
        rcases hz with ⟨_, _, e⟩ | ⟨y, hy, e⟩
        exacts [absurd e Sum.inl_ne_inr, Sum.inr_injective e ▸ hy]
      have hy' : x ∈ (collarModel 2).boundary N.Carrier := by
        rcases hz' with ⟨_, _, e⟩ | ⟨y, hy, e⟩
        exacts [absurd e Sum.inl_ne_inr, Sum.inr_injective e ▸ hy]
      rcases h.1 ⟨hy, hy'⟩ with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact Or.inl ⟨Sum.inr q, (S.mem_range_sumPoint S' (x := Sum.inr q)).2 hq, rfl⟩
      · exact Or.inr ⟨Sum.inr q, (T.mem_range_sumPoint T' (x := Sum.inr q)).2 hq, rfl⟩
    · rintro (⟨q | q, hq, e⟩ | ⟨q | q, hq, e⟩)
      · exact absurd e Sum.inl_ne_inr
      · obtain ⟨h1, h2⟩ := h.2 (Or.inl ⟨q, (S.mem_range_sumPoint S' (x := Sum.inr q)).1 hq,
          Sum.inr_injective e⟩)
        exact ⟨Or.inr ⟨x, h1, rfl⟩, Or.inr ⟨x, h2, rfl⟩⟩
      · exact absurd e Sum.inl_ne_inr
      · obtain ⟨h1, h2⟩ := h.2 (Or.inr ⟨q, (T.mem_range_sumPoint T' (x := Sum.inr q)).1 hq,
          Sum.inr_injective e⟩)
        exact ⟨Or.inr ⟨x, h1, rfl⟩, Or.inr ⟨x, h2, rfl⟩⟩

/-- A meridian in one part of a disjoint union is a meridian there. -/
lemma exists_meridianLoop_inl {a : ℝ → M.Carrier} {D : Set ℝ}
    {γ : C(Circle, ↥(M.sumGraph N).imageᶜ)}
    (hγ : IsMeridianLoop (M.bordism.sum N.bordism).orientation (M.sumGraph N).image
      (Sum.inl ∘ a : ℝ → M.Carrier ⊕ N.Carrier) D γ) :
    ∃ γ' : C(Circle, M.Complement), IsMeridianLoop M.bordism.orientation M.graph.image a D γ' ∧
      (M.complementInl N).comp γ' = γ := by
  obtain ⟨φ, hφ, hinj, hpres, hK, ⟨s, hs, hsc, hsa⟩, hw⟩ := hγ
  have hc : Continuous φ :=
    continuous_iff_continuousAt.2 fun x ↦ ((hφ x).mdifferentiableAt (by simp)).continuousAt
  have hin : ∀ x, ∃ y, Sum.inl y = φ x := fun x ↦
    (isPreconnected_range hc).subset_isClopen ⟨isClosed_range_inl, isOpen_range_inl⟩
      ⟨φ !₂[0, 0, 0], ⟨_, rfl⟩, ⟨a (s 0), ((hsa 0).2).symm⟩⟩ ⟨x, rfl⟩
  choose ψ hψ using hin
  have e : φ = Sum.inl ∘ ψ := funext fun x ↦ (hψ x).symm
  have hψc : Continuous ψ := by
    rw [(Topology.IsEmbedding.inl :
      Topology.IsEmbedding (Sum.inl : M.Carrier → _ ⊕ N.Carrier)).continuous_iff]
    exact e ▸ hc
  have hmem : ∀ y : M.Carrier, (Sum.inl y : M.Carrier ⊕ N.Carrier) ∈ (M.sumGraph N).image ↔
      y ∈ M.graph.image := fun y ↦ by
    rw [EmbeddedRibbonGraph.image_disjointSum]
    simp
  have hk : ∀ w : Circle, ψ !₂[(w : ℂ).re, (w : ℂ).im, 0] ∉ M.graph.image := fun w hm ↦
    (γ w).2 ((congrArg (· ∈ (M.sumGraph N).image) ((hw w).trans (congrFun e _))).mpr
      ((hmem _).2 hm))
  refine ⟨⟨fun w ↦ ⟨_, hk w⟩, by fun_prop⟩, ⟨ψ, fun x ↦ ?_,
    fun x y h ↦ hinj (by rw [e]; exact congrArg Sum.inl h), fun x ↦ ?_, fun x ↦ ?_,
    ⟨s, hs, hsc, fun z ↦ ⟨(hsa z).1, Sum.inl_injective ((hψ _).trans (hsa z).2)⟩⟩,
    fun w ↦ rfl⟩, ?_⟩
  · exact Manifold.isLocalDiffeomorphAt_of_comp_inl hψc.continuousAt (e ▸ hφ x)
  · have h1 := hpres x
    rw [e] at h1
    exact Manifold.preservesOrientationAt_of_comp_inl
      ((Manifold.isLocalDiffeomorphAt_of_comp_inl hψc.continuousAt (e ▸ hφ x)).mdifferentiableAt
        (by simp)) h1
  · rw [← hK x, e]
    exact (hmem _).symm
  · exact ContinuousMap.ext fun w ↦ Subtype.ext ((hψ _).trans (hw w).symm)

/-- A meridian in the second part of a disjoint union is a meridian there. -/
lemma exists_meridianLoop_inr {a : ℝ → N.Carrier} {D : Set ℝ}
    {γ : C(Circle, ↥(M.sumGraph N).imageᶜ)}
    (hγ : IsMeridianLoop (M.bordism.sum N.bordism).orientation (M.sumGraph N).image
      (Sum.inr ∘ a : ℝ → M.Carrier ⊕ N.Carrier) D γ) :
    ∃ γ' : C(Circle, N.Complement), IsMeridianLoop N.bordism.orientation N.graph.image a D γ' ∧
      (M.complementInr N).comp γ' = γ := by
  obtain ⟨φ, hφ, hinj, hpres, hK, ⟨s, hs, hsc, hsa⟩, hw⟩ := hγ
  have hc : Continuous φ :=
    continuous_iff_continuousAt.2 fun x ↦ ((hφ x).mdifferentiableAt (by simp)).continuousAt
  have hin : ∀ x, ∃ y, Sum.inr y = φ x := fun x ↦
    (isPreconnected_range hc).subset_isClopen ⟨isClosed_range_inr, isOpen_range_inr⟩
      ⟨φ !₂[0, 0, 0], ⟨_, rfl⟩, ⟨a (s 0), ((hsa 0).2).symm⟩⟩ ⟨x, rfl⟩
  choose ψ hψ using hin
  have e : φ = Sum.inr ∘ ψ := funext fun x ↦ (hψ x).symm
  have hψc : Continuous ψ := by
    rw [(Topology.IsEmbedding.inr :
      Topology.IsEmbedding (Sum.inr : N.Carrier → M.Carrier ⊕ _)).continuous_iff]
    exact e ▸ hc
  have hmem : ∀ y : N.Carrier, (Sum.inr y : M.Carrier ⊕ N.Carrier) ∈ (M.sumGraph N).image ↔
      y ∈ N.graph.image := fun y ↦ by
    rw [EmbeddedRibbonGraph.image_disjointSum]
    simp
  have hk : ∀ w : Circle, ψ !₂[(w : ℂ).re, (w : ℂ).im, 0] ∉ N.graph.image := fun w hm ↦
    (γ w).2 ((congrArg (· ∈ (M.sumGraph N).image) ((hw w).trans (congrFun e _))).mpr
      ((hmem _).2 hm))
  refine ⟨⟨fun w ↦ ⟨_, hk w⟩, by fun_prop⟩, ⟨ψ, fun x ↦ ?_,
    fun x y h ↦ hinj (by rw [e]; exact congrArg Sum.inr h), fun x ↦ ?_, fun x ↦ ?_,
    ⟨s, hs, hsc, fun z ↦ ⟨(hsa z).1, Sum.inr_injective ((hψ _).trans (hsa z).2)⟩⟩,
    fun w ↦ rfl⟩, ?_⟩
  · exact Manifold.isLocalDiffeomorphAt_of_comp_inr hψc.continuousAt (e ▸ hφ x)
  · have h1 := hpres x
    rw [e] at h1
    exact Manifold.preservesOrientationAt_of_comp_inr
      ((Manifold.isLocalDiffeomorphAt_of_comp_inr hψc.continuousAt (e ▸ hφ x)).mdifferentiableAt
        (by simp)) h1
  · rw [← hK x, e]
    exact (hmem _).symm
  · exact ContinuousMap.ext fun w ↦ Subtype.ext ((hψ _).trans (hw w).symm)

lemma sumClass_meridian (e : (M.sumGraph N).Strand) (γ : C(Circle, ↥(M.sumGraph N).imageᶜ))
    (hγ : IsMeridianLoop (M.bordism.sum N.bordism).orientation (M.sumGraph N).image
      ((M.sumGraph N).curve e) ((M.sumGraph N).domain e) γ) :
    UnrolledWeightModule.weightDegree
      (RelativeCohomologyOne.toHomologyHom (M.sumClass N) (loopHomologyClass γ))
        ((M.sumGraph N).strandColour e) := by
  rcases M.graph.strand_cases N.graph e with ⟨e₁, -, hb, hd, hc⟩ | ⟨e₂, -, hb, hd, hc⟩
  · rw [M.graph.curve_of_band N.graph hb, hd] at hγ
    obtain ⟨γ', hγ', rfl⟩ := M.exists_meridianLoop_inl N hγ
    rw [hc, ← singularHomologyMap_loopHomologyClass,
      ← RelativeCohomologyOne.toHomologyHom_map (M.complementInl N)
        (fun _ h ↦ (M.inl_mem_sumBase N).2 h), M.map_complementInl_sumClass]
    exact M.omega_meridian e₁ γ' hγ'
  · rw [M.graph.curve_of_band_inr N.graph hb, hd] at hγ
    obtain ⟨γ', hγ', rfl⟩ := M.exists_meridianLoop_inr N hγ
    rw [hc, ← singularHomologyMap_loopHomologyClass,
      ← RelativeCohomologyOne.toHomologyHom_map (M.complementInr N)
        (fun _ h ↦ (M.inr_mem_sumBase N).2 h), M.map_complementInr_sumClass]
    exact N.omega_meridian e₂ γ' hγ'

lemma sum_admissible (x : M.Carrier ⊕ N.Carrier)
    (hx : Disjoint (connectedComponent x) (M.bordism.sum N.bordism).inBoundary) :
    (∃ e, CategoryTheory.Projective ((M.sumGraph N).strandColour e) ∧
      (M.sumGraph N).curve e 0 ∈ connectedComponent x) ∨
      ∃ γ : C(Circle, ↥(M.sumGraph N).imageᶜ),
        (γ 1 : M.Carrier ⊕ N.Carrier) ∈ connectedComponent x ∧
        ∀ m : ℤ, RelativeCohomologyOne.toHomologyHom (M.sumClass N) (loopHomologyClass γ) ≠
          QuotientAddGroup.mk (m : ℂ) := by
  rcases x with x | x
  · have hsub : Sum.inl '' connectedComponent x ⊆
        connectedComponent (Sum.inl x : M.Carrier ⊕ N.Carrier) :=
      continuous_inl.image_connectedComponent_subset x
    have hd : Disjoint (connectedComponent x) M.bordism.inBoundary :=
      disjoint_left.2 fun y hy ⟨q, hq⟩ ↦
        disjoint_left.1 hx (hsub ⟨y, hy, rfl⟩) ⟨Sum.inl q, congrArg Sum.inl hq⟩
    rcases M.admissible x hd with ⟨e₁, hp, he⟩ | ⟨γ, hγ, hv⟩
    · obtain ⟨e, hb, -, hc⟩ := M.graph.exists_strand_inl N.graph e₁
      exact Or.inl ⟨e, hc ▸ hp, congrFun (M.graph.curve_of_band N.graph hb) 0 ▸
        hsub ⟨_, he, rfl⟩⟩
    · refine Or.inr ⟨(M.complementInl N).comp γ, hsub ⟨_, hγ, rfl⟩, fun m ↦ ?_⟩
      rw [← singularHomologyMap_loopHomologyClass,
        ← RelativeCohomologyOne.toHomologyHom_map (M.complementInl N)
          (fun _ h ↦ (M.inl_mem_sumBase N).2 h), M.map_complementInl_sumClass]
      exact hv m
  · have hsub : Sum.inr '' connectedComponent x ⊆
        connectedComponent (Sum.inr x : M.Carrier ⊕ N.Carrier) :=
      continuous_inr.image_connectedComponent_subset x
    have hd : Disjoint (connectedComponent x) N.bordism.inBoundary :=
      disjoint_left.2 fun y hy ⟨q, hq⟩ ↦
        disjoint_left.1 hx (hsub ⟨y, hy, rfl⟩) ⟨Sum.inr q, congrArg Sum.inr hq⟩
    rcases N.admissible x hd with ⟨e₁, hp, he⟩ | ⟨γ, hγ, hv⟩
    · obtain ⟨e, hb, -, hc⟩ := M.graph.exists_strand_inr N.graph e₁
      exact Or.inl ⟨e, hc ▸ hp, congrFun (M.graph.curve_of_band_inr N.graph hb) 0 ▸
        hsub ⟨_, he, rfl⟩⟩
    · refine Or.inr ⟨(M.complementInr N).comp γ, hsub ⟨_, hγ, rfl⟩, fun m ↦ ?_⟩
      rw [← singularHomologyMap_loopHomologyClass,
        ← RelativeCohomologyOne.toHomologyHom_map (M.complementInr N)
          (fun _ h ↦ (M.inr_mem_sumBase N).2 h), M.map_complementInr_sumClass]
      exact hv m

lemma sumClass_inFace
    (f : C((S.disjointUnion S').Punctured, ↥(M.sumGraph N).imageᶜ))
    (h : MapsTo f (S.disjointUnion S').baseSet (Subtype.val ⁻¹' M.sumBase N))
    (hf : ∀ q, (f q).1 = (M.bordism.sum N.bordism).inFace q.1) :
    RelativeCohomologyOne.map f h (M.sumClass N) = (S.disjointUnion S').omega :=
  M.map_sumClass_face N S S' M.inPunctured M.mapsTo_inPunctured N.inPunctured N.mapsTo_inPunctured
    f h (fun q ↦ (hf q).trans (by rcases q with ⟨x | x, hq⟩ <;> rfl))
    M.map_inPunctured_omega N.map_inPunctured_omega

lemma sumClass_outFace
    (f : C((T.disjointUnion T').Punctured, ↥(M.sumGraph N).imageᶜ))
    (h : MapsTo f (T.disjointUnion T').baseSet (Subtype.val ⁻¹' M.sumBase N))
    (hf : ∀ q, (f q).1 = (M.bordism.sum N.bordism).outFace q.1) :
    RelativeCohomologyOne.map f h (M.sumClass N) = (T.disjointUnion T').omega :=
  M.map_sumClass_face N T T' M.outPunctured M.mapsTo_outPunctured N.outPunctured
    N.mapsTo_outPunctured f h (fun q ↦ (hf q).trans (by rcases q with ⟨x | x, hq⟩ <;> rfl))
    M.map_outPunctured_omega N.map_outPunctured_omega

/-- The disjoint union of two decorated cobordisms. -/
def disjointSum : DecoratedCobordism (S.disjointUnion S') (T.disjointUnion T') where
  toWeightedBordism := M.toWeightedBordism.sum N.toWeightedBordism
  graph := M.sumGraph N
  endEquiv := M.sumEndEquiv N
  isMarkedEnd := M.isMarkedEnd_sum N
  image_inter_boundary := M.image_inter_boundary_sum N
  omega := M.sumClass N
  omega_inFace := M.sumClass_inFace N
  omega_outFace := M.sumClass_outFace N
  omega_meridian := M.sumClass_meridian N
  admissible := M.sum_admissible N

/-- The disjoint sum is a disjoint union. -/
theorem isDisjointUnion_disjointSum : IsDisjointUnion M N (M.disjointSum N) := by
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _,
    fun _ ↦ rfl, fun _ ↦ rfl, ?_, M.graph.couponsAlong_disjointSum N.graph,
    M.graph.strandsAlong_disjointSum N.graph,
    ⟨M.complementInl N, fun _ h ↦ (M.inl_mem_sumBase N).2 h, fun _ ↦ rfl,
      M.map_complementInl_sumClass N⟩,
    M.complementInr N, fun _ h ↦ (M.inr_mem_sumBase N).2 h, fun _ ↦ rfl,
    M.map_complementInr_sumClass N⟩
  exact (image_id _).trans (M.graph.image_disjointSum N.graph)

/-- Decorated cobordisms have disjoint unions. -/
theorem exists_isDisjointUnion : ∃ K, IsDisjointUnion M N K :=
  ⟨_, M.isDisjointUnion_disjointSum N⟩

end DecoratedCobordism

end Canon

end
