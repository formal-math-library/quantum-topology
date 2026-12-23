import Canon.Other.Proofs.Lemmas.Algebra.MaslovSum
import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GraphsAlong
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnionCongr

/-!
# Composites of disjoint unions

Gluings side by side glue the disjoint sums, the Maslov index being additive, so the disjoint
union of two composites is the composite of the disjoint unions.

## Main results

* `Canon.DecoratedCobordism.IsGluing.disjointSum`;
* `Canon.DecoratedCobordism.IsComposite.disjointUnion`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace Bordism

variable {X Y X' Y' : ClosedOrientedManifold 2} (W : Bordism X Y) (V : Bordism X' Y')

/-- A pushed subspace of a disjoint union is pushed part by part. -/
theorem pushLagrangian_sum (L : Submodule ℝ (RealFirstCohomology X.carrier))
    (L' : Submodule ℝ (RealFirstCohomology X'.carrier)) :
    (W.sum V).pushLagrangian (L.comap (RealFirstCohomology.map inlMap) ⊓
        L'.comap (RealFirstCohomology.map inrMap)) =
      (W.pushLagrangian L).comap (RealFirstCohomology.map inlMap) ⊓
        (V.pushLagrangian L').comap (RealFirstCohomology.map inrMap) := by
  ext w
  rw [pushLagrangian_eq, mem_relationImage, Submodule.mem_inf, Submodule.mem_comap,
    Submodule.mem_comap, pushLagrangian_eq, pushLagrangian_eq, mem_relationImage, mem_relationImage]
  constructor
  · rintro ⟨v, ⟨hv, hv'⟩, h⟩
    obtain ⟨h₁, h₂⟩ := (boundaryRelation_sum W V (v, w)).1 h
    exact ⟨⟨_, hv, h₁⟩, ⟨_, hv', h₂⟩⟩
  · rintro ⟨⟨v, hv, h⟩, ⟨v', hv', h'⟩⟩
    obtain ⟨u, rfl, rfl⟩ := exists_map_inlMap_eq_map_inrMap_eq v v'
    exact ⟨u, ⟨hv, hv'⟩, (boundaryRelation_sum W V (u, w)).2 ⟨h, h'⟩⟩

/-- A pulled subspace of a disjoint union is pulled part by part. -/
theorem pullLagrangian_sum (L : Submodule ℝ (RealFirstCohomology Y.carrier))
    (L' : Submodule ℝ (RealFirstCohomology Y'.carrier)) :
    (W.sum V).pullLagrangian (L.comap (RealFirstCohomology.map inlMap) ⊓
        L'.comap (RealFirstCohomology.map inrMap)) =
      (W.pullLagrangian L).comap (RealFirstCohomology.map inlMap) ⊓
        (V.pullLagrangian L').comap (RealFirstCohomology.map inrMap) := by
  ext w
  rw [pullLagrangian_eq, mem_relationPreimage, Submodule.mem_inf, Submodule.mem_comap,
    Submodule.mem_comap, pullLagrangian_eq, pullLagrangian_eq, mem_relationPreimage,
    mem_relationPreimage]
  constructor
  · rintro ⟨v, ⟨hv, hv'⟩, h⟩
    obtain ⟨h₁, h₂⟩ := (boundaryRelation_sum W V (w, v)).1 h
    exact ⟨⟨_, hv, h₁⟩, ⟨_, hv', h₂⟩⟩
  · rintro ⟨⟨v, hv, h⟩, ⟨v', hv', h'⟩⟩
    obtain ⟨u, rfl, rfl⟩ := exists_map_inlMap_eq_map_inrMap_eq v v'
    exact ⟨u, ⟨hv, hv'⟩, (boundaryRelation_sum W V (w, u)).2 ⟨h, h'⟩⟩

end Bordism

variable {M M' N N' : Type} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N]
  [TopologicalSpace N']
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M']
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) N]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) N']

/-- Two immersions side by side are an immersion. -/
lemma injective_differential_sumMap {f : M → N} {g : M' → N'}
    (hf : ContMDiff (collarModel 2) (collarModel 2) ∞ f)
    (hg : ContMDiff (collarModel 2) (collarModel 2) ∞ g)
    (hf' : ∀ x, Injective (differential (collarModel 2) (collarModel 2) f x))
    (hg' : ∀ x, Injective (differential (collarModel 2) (collarModel 2) g x)) (x : M ⊕ M') :
    Injective (differential (collarModel 2) (collarModel 2) (Sum.map f g) x) := by
  have hfg := (hf.sumMap hg).mdifferentiable (by simp)
  rcases x with x | x
  · have h1 := mfderiv_comp x (hfg (Sum.inl x)) (mdifferentiableAt_inl x)
    have h2 := mfderiv_comp x (mdifferentiableAt_inl (I := collarModel 2) (M' := N') (f x))
      (hf.mdifferentiable (by simp) x)
    rw [show Sum.map f g ∘ Sum.inl = Sum.inl ∘ f from rfl, h2,
      mfderiv_sumInl (q := x) (p := Sum.inl x),
      mfderiv_sumInl (q := f x) (p := Sum.inl (f x))] at h1
    intro a b h
    exact hf' x ((DFunLike.congr_fun h1 a).trans (h.trans (DFunLike.congr_fun h1 b).symm))
  · have h1 := mfderiv_comp x (hfg (Sum.inr x)) (mdifferentiableAt_inr x)
    have h2 := mfderiv_comp x (mdifferentiableAt_inr (I := collarModel 2) (M := N) (g x))
      (hg.mdifferentiable (by simp) x)
    rw [show Sum.map f g ∘ Sum.inr = Sum.inr ∘ g from rfl, h2,
      mfderiv_sumInr (q' := x), mfderiv_sumInr (q' := g x)] at h1
    intro a b h
    exact hg' x ((DFunLike.congr_fun h1 a).trans (h.trans (DFunLike.congr_fun h1 b).symm))

namespace DecoratedCobordism

open DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {R S T R' S' T' : DecoratedSurface r}
  {A₁ : DecoratedCobordism R S} {A₂ : DecoratedCobordism S T} {A : DecoratedCobordism R T}
  {B₁ : DecoratedCobordism R' S'} {B₂ : DecoratedCobordism S' T'} {B : DecoratedCobordism R' T'}

/-- A class of a disjoint sum that restricts to classes of the parts restricts, along maps into
the parts, to the class of a sum. -/
lemma exists_map_eq_disjointSum_omega {P Q P' Q' : DecoratedSurface r}
    {M : DecoratedCobordism P Q} {N : DecoratedCobordism P' Q'} {u : M.Carrier → A.Carrier}
    {v : N.Carrier → B.Carrier} {sA : Set A.Complement} {sB : Set B.Complement}
    {t : Set (A.disjointSum B).Complement}
    {cA : RelativeCohomologyOne A.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) sA}
    {cB : RelativeCohomologyOne B.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) sB}
    {c : RelativeCohomologyOne (A.disjointSum B).Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) t}
    {hl : MapsTo (A.complementInl B) sA t} {hr : MapsTo (A.complementInr B) sB t}
    (hcl : RelativeCohomologyOne.map (A.complementInl B) hl c = cA)
    (hcr : RelativeCohomologyOne.map (A.complementInr B) hr c = cB)
    {f : C(M.Complement, A.Complement)} {g : C(N.Complement, B.Complement)}
    (hf : MapsTo f (Subtype.val ⁻¹' M.basePoints) sA)
    (hg : MapsTo g (Subtype.val ⁻¹' N.basePoints) sB)
    (hfu : ∀ p, (f p : A.Carrier) = u p.1) (hgv : ∀ p, (g p : B.Carrier) = v p.1)
    (hfω : RelativeCohomologyOne.map f hf cA = M.omega)
    (hgω : RelativeCohomologyOne.map g hg cB = N.omega) :
    ∃ (F : C((M.disjointSum N).Complement, (A.disjointSum B).Complement))
      (hF : MapsTo F (Subtype.val ⁻¹' (M.disjointSum N).basePoints) t),
      (∀ p, (F p).1 = Sum.map u v p.1) ∧
        RelativeCohomologyOne.map F hF c = (M.disjointSum N).omega := by
  let F : C((M.disjointSum N).Complement, (A.disjointSum B).Complement) :=
    ⟨fun p ↦ Sum.elim (A.complementInl B ∘ f) (A.complementInr B ∘ g) (M.complementSplit N p),
      (((A.complementInl B).continuous.comp f.continuous).sumElim
        ((A.complementInr B).continuous.comp g.continuous)).comp
          (M.complementSplit N).continuous⟩
  have hFv : ∀ p, (F p).1 = Sum.map u v p.1 := fun p ↦ by
    rw [← M.map_complementSplit N p]
    show (Sum.elim (A.complementInl B ∘ f) (A.complementInr B ∘ g)
      (M.complementSplit N p)).1 = _
    rcases M.complementSplit N p with a | a
    exacts [congrArg Sum.inl (hfu a), congrArg Sum.inr (hgv a)]
  have hF : MapsTo F (Subtype.val ⁻¹' (M.disjointSum N).basePoints) t := fun p hp ↦ by
    have h := M.mapsTo_complementSplit N hp
    show Sum.elim (A.complementInl B ∘ f) (A.complementInr B ∘ g) (M.complementSplit N p) ∈ t
    rcases hs : M.complementSplit N p with a | a <;> rw [hs] at h
    exacts [hl (hf h), hr (hg h)]
  refine ⟨F, hF, hFv, RelativeCohomologyOne.eq_of_restrict_parts (M.complementInl N)
    (fun _ h ↦ (M.inl_mem_sumBase N).2 h) (M.complementInr N)
    (fun _ h ↦ (M.inr_mem_sumBase N).2 h) (M.complementSplit N) (M.mapsTo_complementSplit N)
    (fun z ↦ Subtype.ext ?_) ?_ ?_⟩
  · refine Eq.trans ?_ (M.map_complementSplit N z)
    rcases M.complementSplit N z with a | a <;> rfl
  · refine ((RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_).trans
      (M.map_complementInl_sumClass N).symm
    rw [← hfω, ← hcl]
    refine Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm
    exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p ↦ Subtype.ext
      ((hFv (M.complementInl N p)).trans (congrArg Sum.inl (hfu p).symm))) _ _ _
  · refine ((RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_).trans
      (M.map_complementInr_sumClass N).symm
    rw [← hgω, ← hcr]
    refine Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm
    exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p ↦ Subtype.ext
      ((hFv (M.complementInr N p)).trans (congrArg Sum.inr (hgv p).symm))) _ _ _

/-- The weight of a gluing of sums. -/
lemma weight_disjointSum_of_halves
    (hwA : A.weight = A₁.weight + A₂.weight - maslovIndex S.surface.cupForm
      (A₁.bordism.pushLagrangian R.lagrangian) S.lagrangian
      (A₂.bordism.pullLagrangian T.lagrangian))
    (hwB : B.weight = B₁.weight + B₂.weight - maslovIndex S'.surface.cupForm
      (B₁.bordism.pushLagrangian R'.lagrangian) S'.lagrangian
      (B₂.bordism.pullLagrangian T'.lagrangian)) :
    (A.disjointSum B).weight = (A₁.disjointSum B₁).weight + (A₂.disjointSum B₂).weight -
      maslovIndex (S.disjointUnion S').surface.cupForm
        ((A₁.disjointSum B₁).bordism.pushLagrangian (R.disjointUnion R').lagrangian)
        (S.disjointUnion S').lagrangian
        ((A₂.disjointSum B₂).bordism.pullLagrangian (T.disjointUnion T').lagrangian) := by
  show A.weight + B.weight = A₁.weight + B₁.weight + (A₂.weight + B₂.weight) -
    maslovIndex (S.surface.disjointUnion S'.surface).cupForm
      ((A₁.bordism.sum B₁.bordism).pushLagrangian
        (R.lagrangian.comap (RealFirstCohomology.map inlMap) ⊓
          R'.lagrangian.comap (RealFirstCohomology.map inrMap)))
      (S.lagrangian.comap (RealFirstCohomology.map inlMap) ⊓
        S'.lagrangian.comap (RealFirstCohomology.map inrMap))
      ((A₂.bordism.sum B₂.bordism).pullLagrangian
        (T.lagrangian.comap (RealFirstCohomology.map inlMap) ⊓
          T'.lagrangian.comap (RealFirstCohomology.map inrMap)))
  have : FiniteDimensional ℝ (RealFirstCohomology (S.surface.carrier ⊕ S'.surface.carrier)) :=
    (S.surface.disjointUnion S'.surface).finiteDimensional_realFirstCohomology
  rw [Bordism.pushLagrangian_sum, Bordism.pullLagrangian_sum,
    maslovIndex_directSum
      (RealFirstCohomology.map inlMap) (RealFirstCohomology.map inrMap)
      exists_map_inlMap_eq_map_inrMap_eq
      (ClosedOrientedManifold.cupForm_disjointUnion S.surface S'.surface), hwA, hwB]
  ring

/-- The coupons of a gluing of sums. -/
lemma couponsAlong_disjointSum_of_halves {a₁ : A₁.Carrier → A.Carrier}
    {a₂ : A₂.Carrier → A.Carrier} {b₁ : B₁.Carrier → B.Carrier} {b₂ : B₂.Carrier → B.Carrier}
    (hcpA : A.graph.couponsAlong id = A₁.graph.couponsAlong a₁ ∪ A₂.graph.couponsAlong a₂)
    (hcpB : B.graph.couponsAlong id = B₁.graph.couponsAlong b₁ ∪ B₂.graph.couponsAlong b₂) :
    (A.sumGraph B).couponsAlong id = (A₁.sumGraph B₁).couponsAlong (Sum.map a₁ b₁) ∪
      (A₂.sumGraph B₂).couponsAlong (Sum.map a₂ b₂) := by
  simp only [sumGraph]
  rw [A.graph.couponsAlong_disjointSum B.graph,
    A₁.graph.couponsAlong_disjointSum_sumElim B₁.graph,
    A₂.graph.couponsAlong_disjointSum_sumElim B₂.graph,
    show Sum.map a₁ b₁ ∘ Sum.inl = Sum.inl ∘ a₁ from rfl,
    show Sum.map a₁ b₁ ∘ Sum.inr = Sum.inr ∘ b₁ from rfl,
    show Sum.map a₂ b₂ ∘ Sum.inl = Sum.inl ∘ a₂ from rfl,
    show Sum.map a₂ b₂ ∘ Sum.inr = Sum.inr ∘ b₂ from rfl]
  rw [show A.graph.couponsAlong (Sum.inl : A.Carrier → A.Carrier ⊕ B.Carrier) =
      A₁.graph.couponsAlong (Sum.inl ∘ a₁) ∪ A₂.graph.couponsAlong (Sum.inl ∘ a₂) by
    rw [A₁.graph.couponsAlong_comp a₁, A₂.graph.couponsAlong_comp a₂, ← image_union, ← hcpA,
      ← A.graph.couponsAlong_comp id]
    rfl,
    show B.graph.couponsAlong (Sum.inr : B.Carrier → A.Carrier ⊕ B.Carrier) =
      B₁.graph.couponsAlong (Sum.inr ∘ b₁) ∪ B₂.graph.couponsAlong (Sum.inr ∘ b₂) by
    rw [B₁.graph.couponsAlong_comp b₁, B₂.graph.couponsAlong_comp b₂, ← image_union, ← hcpB,
      ← B.graph.couponsAlong_comp id]
    rfl]
  exact union_union_union_comm _ _ _ _

/-- The strands of a gluing of sums. -/
lemma strandsAlong_disjointSum_of_halves {a₁ : A₁.Carrier → A.Carrier}
    {a₂ : A₂.Carrier → A.Carrier} {b₁ : B₁.Carrier → B.Carrier} {b₂ : B₂.Carrier → B.Carrier}
    (ha₁ : MDifferentiable (collarModel 2) (collarModel 2) a₁)
    (ha₂ : MDifferentiable (collarModel 2) (collarModel 2) a₂)
    (hb₁ : MDifferentiable (collarModel 2) (collarModel 2) b₁)
    (hb₂ : MDifferentiable (collarModel 2) (collarModel 2) b₂)
    (hstA : A.graph.strandsAlong (collarModel 2) id univ =
      A₁.graph.strandsAlong (collarModel 2) a₁ univ ∪ A₂.graph.strandsAlong (collarModel 2) a₂ univ)
    (hstB : B.graph.strandsAlong (collarModel 2) id univ =
      B₁.graph.strandsAlong (collarModel 2) b₁ univ ∪
        B₂.graph.strandsAlong (collarModel 2) b₂ univ) :
    (A.sumGraph B).strandsAlong (collarModel 2) id univ =
      (A₁.sumGraph B₁).strandsAlong (collarModel 2) (Sum.map a₁ b₁) univ ∪
        (A₂.sumGraph B₂).strandsAlong (collarModel 2) (Sum.map a₂ b₂) univ := by
  have hinl : MDifferentiable (collarModel 2) (collarModel 2)
      (Sum.inl : A.Carrier → A.Carrier ⊕ B.Carrier) := mdifferentiableAt_inl
  have hinr : MDifferentiable (collarModel 2) (collarModel 2)
      (Sum.inr : B.Carrier → A.Carrier ⊕ B.Carrier) := mdifferentiableAt_inr
  simp only [sumGraph]
  have hm₁ : MDifferentiable (collarModel 2) (collarModel 2) (Sum.map a₁ b₁) :=
    mdifferentiable_sumElim (hinl.comp ha₁) (hinr.comp hb₁)
  have hm₂ : MDifferentiable (collarModel 2) (collarModel 2) (Sum.map a₂ b₂) :=
    mdifferentiable_sumElim (hinl.comp ha₂) (hinr.comp hb₂)
  rw [EmbeddedRibbonGraph.strandsAlong_disjointSum,
    EmbeddedRibbonGraph.strandsAlong_disjointSum_sumElim _ _
      hm₁,
    EmbeddedRibbonGraph.strandsAlong_disjointSum_sumElim _ _
      hm₂]
  rw [show A.graph.strandsAlong (collarModel 2)
        (Sum.inl : A.Carrier → A.Carrier ⊕ B.Carrier) univ =
      A₁.graph.strandsAlong (collarModel 2) (Sum.inl ∘ a₁) univ ∪
        A₂.graph.strandsAlong (collarModel 2) (Sum.inl ∘ a₂) univ by
    rw [A₁.graph.strandsAlong_comp ha₁ hinl,
      A₂.graph.strandsAlong_comp ha₂ hinl, ← image_union, ← hstA,
      ← A.graph.strandsAlong_comp mdifferentiable_id hinl]
    rfl,
    show B.graph.strandsAlong (collarModel 2)
        (Sum.inr : B.Carrier → A.Carrier ⊕ B.Carrier) univ =
      B₁.graph.strandsAlong (collarModel 2) (Sum.inr ∘ b₁) univ ∪
        B₂.graph.strandsAlong (collarModel 2) (Sum.inr ∘ b₂) univ by
    rw [B₁.graph.strandsAlong_comp hb₁ hinr,
      B₂.graph.strandsAlong_comp hb₂ hinr, ← image_union, ← hstB,
      ← B.graph.strandsAlong_comp mdifferentiable_id hinr]
    rfl]
  exact union_union_union_comm _ _ _ _

/-- Gluings side by side give a gluing of the disjoint sums. -/
theorem IsGluing.disjointSum (hA : IsGluing A₁ A₂ A) (hB : IsGluing B₁ B₂ B) :
    IsGluing (A₁.disjointSum B₁) (A₂.disjointSum B₂) (A.disjointSum B) := by
  obtain ⟨hwA, a₁, a₂, ⟨ha₁, ha₁i, ha₁d, ha₁o⟩, ⟨ha₂, ha₂i, ha₂d, ha₂o⟩, huA, hiA, hmA, hinA,
    houtA, himgA, hcpA, hstA, cA, ⟨f₁, k₁, e₁, c₁⟩, ⟨f₂, k₂, e₂, c₂⟩, cMA⟩ := hA
  obtain ⟨hwB, b₁, b₂, ⟨hb₁, hb₁i, hb₁d, hb₁o⟩, ⟨hb₂, hb₂i, hb₂d, hb₂o⟩, huB, hiB, hmB, hinB,
    houtB, himgB, hcpB, hstB, cB, ⟨g₁, l₁, d₁, c₁'⟩, ⟨g₂, l₂, d₂, c₂'⟩, cMB⟩ := hB
  let j₁ : (A₁.disjointSum B₁).Carrier → (A.disjointSum B).Carrier := Sum.map a₁ b₁
  let j₂ : (A₂.disjointSum B₂).Carrier → (A.disjointSum B).Carrier := Sum.map a₂ b₂
  have himg : (A.disjointSum B).graph.image =
      j₁ '' (A₁.disjointSum B₁).graph.image ∪ j₂ '' (A₂.disjointSum B₂).graph.image := by
    show (A.sumGraph B).image =
      Sum.map a₁ b₁ '' (A₁.sumGraph B₁).image ∪ Sum.map a₂ b₂ '' (A₂.sumGraph B₂).image
    simp only [sumGraph, EmbeddedRibbonGraph.image_disjointSum, himgA, himgB, image_union,
      image_image, Sum.map_inl, Sum.map_inr]
    exact union_union_union_comm _ _ _ _
  have hseam : ∀ z ∈ j₁ '' ((A₁.disjointSum B₁).bordism.outFace ''
      range (S.disjointUnion S').basePoint),
      Sum.elim (· ∈ a₁ '' (A₁.bordism.outFace '' range S.basePoint))
        (· ∈ b₁ '' (B₁.bordism.outFace '' range S'.basePoint)) z := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rcases (range_sumBasePoint (S := S) (T := S')).subset hy with ⟨y', hy', rfl⟩ | ⟨y', hy', rfl⟩
    · exact ⟨_, ⟨y', hy', rfl⟩, rfl⟩
    · exact ⟨_, ⟨y', hy', rfl⟩, rfl⟩
  have hseam_inl : ∀ z ∈ a₁ '' (A₁.bordism.outFace '' range S.basePoint),
      (Sum.inl z : (A.disjointSum B).Carrier) ∈ j₁ '' ((A₁.disjointSum B₁).bordism.outFace ''
        range (S.disjointUnion S').basePoint) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨Sum.inl y, range_sumBasePoint.superset (Or.inl ⟨y, hy, rfl⟩), rfl⟩, rfl⟩
  have hseam_inr : ∀ z ∈ b₁ '' (B₁.bordism.outFace '' range S'.basePoint),
      (Sum.inr z : (A.disjointSum B).Carrier) ∈ j₁ '' ((A₁.disjointSum B₁).bordism.outFace ''
        range (S.disjointUnion S').basePoint) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨Sum.inr y, range_sumBasePoint.superset (Or.inr ⟨y, hy, rfl⟩), rfl⟩, rfl⟩
  let t : Set (A.disjointSum B).Complement := Subtype.val ⁻¹' ((A.disjointSum B).basePoints ∪
    j₁ '' ((A₁.disjointSum B₁).bordism.outFace '' range (S.disjointUnion S').basePoint))
  have hq : MapsTo (A.complementSplit B) t
      (Sum.elim (· ∈ Subtype.val ⁻¹' (A.basePoints ∪
          a₁ '' (A₁.bordism.outFace '' range S.basePoint)))
        (· ∈ Subtype.val ⁻¹' (B.basePoints ∪
          b₁ '' (B₁.bordism.outFace '' range S'.basePoint)))) := by
    rintro ⟨x | x, hx⟩ (h | h)
    exacts [Or.inl ((A.inl_mem_sumBase B).1 h), Or.inr (hseam _ h),
      Or.inl ((A.inr_mem_sumBase B).1 h), Or.inr (hseam _ h)]
  let c := RelativeCohomologyOne.map (A.complementSplit B) hq (RelativeCohomologyOne.sum cA cB)
  have hl : MapsTo (A.complementInl B) (Subtype.val ⁻¹' (A.basePoints ∪
      a₁ '' (A₁.bordism.outFace '' range S.basePoint))) t := fun p hp ↦
    hp.imp (fun h ↦ (A.inl_mem_sumBase B).2 h) (hseam_inl _)
  have hr : MapsTo (A.complementInr B) (Subtype.val ⁻¹' (B.basePoints ∪
      b₁ '' (B₁.bordism.outFace '' range S'.basePoint))) t := fun p hp ↦
    hp.imp (fun h ↦ (A.inr_mem_sumBase B).2 h) (hseam_inr _)
  have hcl : RelativeCohomologyOne.map (A.complementInl B) hl c = cA :=
    (RelativeCohomologyOne.map_map _ _ _ _ _).trans (RelativeCohomologyOne.map_inl_sum cA cB)
  have hcr : RelativeCohomologyOne.map (A.complementInr B) hr c = cB :=
    (RelativeCohomologyOne.map_map _ _ _ _ _).trans (RelativeCohomologyOne.map_inr_sum cA cB)
  obtain ⟨F₁, hF₁, hF₁v, hF₁c⟩ := exists_map_eq_disjointSum_omega hcl hcr k₁ l₁ e₁ d₁ c₁ c₁'
  obtain ⟨F₂, hF₂, hF₂v, hF₂c⟩ := exists_map_eq_disjointSum_omega hcl hcr k₂ l₂ e₂ d₂ c₂ c₂'
  refine ⟨?_, j₁, j₂,
    ⟨ha₁.sumMap hb₁, ha₁i.sumMap hb₁i, injective_differential_sumMap ha₁ hb₁ ha₁d hb₁d,
      ha₁o.sumMap hb₁o (ha₁.mdifferentiable (by simp)) (hb₁.mdifferentiable (by simp))⟩,
    ⟨ha₂.sumMap hb₂, ha₂i.sumMap hb₂i, injective_differential_sumMap ha₂ hb₂ ha₂d hb₂d,
      ha₂o.sumMap hb₂o (ha₂.mdifferentiable (by simp)) (hb₂.mdifferentiable (by simp))⟩,
    ?_, ?_, ?_, ?_, ?_, himg, ?_, ?_, c, ⟨F₁, hF₁, hF₁v, hF₁c⟩, ⟨F₂, hF₂, hF₂v, hF₂c⟩, ?_⟩
  · exact weight_disjointSum_of_halves hwA hwB
  · refine eq_univ_of_forall fun z ↦ ?_
    rcases z with z | z
    · rcases huA.superset (mem_univ z) with ⟨x, rfl⟩ | ⟨x, rfl⟩
      exacts [Or.inl ⟨Sum.inl x, rfl⟩, Or.inr ⟨Sum.inl x, rfl⟩]
    · rcases huB.superset (mem_univ z) with ⟨x, rfl⟩ | ⟨x, rfl⟩
      exacts [Or.inl ⟨Sum.inr x, rfl⟩, Or.inr ⟨Sum.inr x, rfl⟩]
  · ext z
    constructor
    · rintro ⟨⟨x, rfl⟩, y, hy⟩
      rcases x with x | x <;> rcases y with y | y
      · obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hiA.subset ⟨⟨x, rfl⟩, y, Sum.inl_injective hy⟩
        exact ⟨_, ⟨Sum.inl w, rfl⟩, congrArg Sum.inl hw⟩
      · exact absurd hy Sum.inr_ne_inl
      · exact absurd hy Sum.inl_ne_inr
      · obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hiB.subset ⟨⟨x, rfl⟩, y, Sum.inr_injective hy⟩
        exact ⟨_, ⟨Sum.inr w, rfl⟩, congrArg Sum.inr hw⟩
    · rintro ⟨_, ⟨w | w, rfl⟩, rfl⟩
      · obtain ⟨-, y, hy⟩ := hiA.superset ⟨_, ⟨w, rfl⟩, rfl⟩
        exact ⟨⟨_, rfl⟩, Sum.inl y, congrArg Sum.inl hy⟩
      · obtain ⟨-, y, hy⟩ := hiB.superset ⟨_, ⟨w, rfl⟩, rfl⟩
        exact ⟨⟨_, rfl⟩, Sum.inr y, congrArg Sum.inr hy⟩
  · rintro (y | y)
    exacts [congrArg Sum.inl (hmA y), congrArg Sum.inr (hmB y)]
  · rintro (x | x)
    exacts [congrArg Sum.inl (hinA x), congrArg Sum.inr (hinB x)]
  · rintro (z | z)
    exacts [congrArg Sum.inl (houtA z), congrArg Sum.inr (houtB z)]
  · exact couponsAlong_disjointSum_of_halves hcpA hcpB
  · exact strandsAlong_disjointSum_of_halves (ha₁.mdifferentiable (by simp))
      (ha₂.mdifferentiable (by simp)) (hb₁.mdifferentiable (by simp))
      (hb₂.mdifferentiable (by simp)) hstA hstB
  · refine RelativeCohomologyOne.eq_of_restrict_parts (A.complementInl B)
      (fun _ h ↦ (A.inl_mem_sumBase B).2 h) (A.complementInr B)
      (fun _ h ↦ (A.inr_mem_sumBase B).2 h) (A.complementSplit B) (A.mapsTo_complementSplit B)
      (fun z ↦ Subtype.ext ?_) ?_ ?_
    · refine Eq.trans ?_ (A.map_complementSplit B z)
      rcases A.complementSplit B z with a | a <;> rfl
    · refine ((RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_).trans
        (A.map_complementInl_sumClass B).symm
      rw [← cMA, ← hcl]
      refine Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm
      exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun _ ↦ rfl) _ _ _
    · refine ((RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_).trans
        (A.map_complementInr_sumClass B).symm
      rw [← cMB, ← hcr]
      refine Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm
      exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun _ ↦ rfl) _ _ _

/-- The union of two composites is a composite of the unions. -/
theorem IsComposite.disjointUnion {M₁ : DecoratedCobordism R S} {M₂ : DecoratedCobordism S T}
    {M : DecoratedCobordism R T} {N₁ : DecoratedCobordism R' S'} {N₂ : DecoratedCobordism S' T'}
    {N : DecoratedCobordism R' T'}
    {K₁ : DecoratedCobordism (R.disjointUnion R') (S.disjointUnion S')}
    {K₂ : DecoratedCobordism (S.disjointUnion S') (T.disjointUnion T')}
    {K : DecoratedCobordism (R.disjointUnion R') (T.disjointUnion T')}
    (hM : IsComposite M₁ M₂ M) (hN : IsComposite N₁ N₂ N) (hK₁ : IsDisjointUnion M₁ N₁ K₁)
    (hK₂ : IsDisjointUnion M₂ N₂ K₂) (hK : IsDisjointUnion M N K) : IsComposite K₁ K₂ K := by
  obtain ⟨A₁, A₂, A, a₁, a₂, a, hA⟩ := hM
  obtain ⟨B₁, B₂, B, b₁, b₂, b, hB⟩ := hN
  exact ⟨_, _, _, hK₁.isDiffeomorphic (isDisjointUnion_disjointSum A₁ B₁) a₁ b₁,
    hK₂.isDiffeomorphic (isDisjointUnion_disjointSum A₂ B₂) a₂ b₂,
    hK.isDiffeomorphic (isDisjointUnion_disjointSum A B) a b, hA.disjointSum hB⟩

end DecoratedCobordism

end Canon

end
