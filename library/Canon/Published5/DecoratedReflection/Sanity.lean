/-
Tests for the reflection of a decorated cobordism.
-/
import Canon.CGP.CobordismGluing
import Canon.CGP.Cylinder
import Canon.CGP.DecoratedCobordism.Sanity
import Canon.CGP.Pants.Sanity
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.Bordism.PushLagrangian
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.FloerTheory.AbsoluteGrading.MeyerMaslov
import Canon.Models.Published5.TurnedCobordism
import Canon.Published5.DecoratedReflection

/-!
# Tests for the reflection of a decorated cobordism

* Running the edges of a figure backwards exchanges the two bases of every coupon, and doing it
  twice gives the figure back.
* Reflections are unique up to diffeomorphism, and reflecting twice gives the decorated cobordism
  back.  They exist when the coupons are coloured by isomorphisms and the components that do not
  meet the outgoing end are admissible.
* A reflection has the old colours on its ribbons and the inverse colours on its coupons.
* The reflection of a composition is the composition of the reflections in the other order, and the
  reflections of the mapping cylinder of `f` are the mapping cylinders of the inverse of `f`.
* The reflection of the pants `P_{k,l}^{k+l}` is the cobordism `P_{k+l}^{k,l}` of the source, with
  the coupon `σ^{k+l} → σ^k ⊗ σ^l`.
* The weight changes its sign: with its old weight, when this is not zero, the reflected cobordism
  is not a reflection.
-/

namespace Published5.DecoratedCobordism.Sanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory CGP TurnedCobordism QuantumGroup.UnrolledSl2
  RibbonGraphB Set

variable {r : ℕ}

section Figure

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]

/-- **The reflection of the square exchanges its two bases** and keeps the first coordinate, and two
reflections are the identity. -/
theorem exchangeBases_bases (q : unitSquare) :
    (((exchangeBases q : ℝ × ℝ).2 = 1 ↔ (q : ℝ × ℝ).2 = 0) ∧
      ((exchangeBases q : ℝ × ℝ).2 = 0 ↔ (q : ℝ × ℝ).2 = 1)) ∧
      (exchangeBases q : ℝ × ℝ).1 = (q : ℝ × ℝ).1 ∧ exchangeBases (exchangeBases q) = q := by
  refine ⟨⟨?_, ?_⟩, rfl, Subtype.ext (Prod.ext rfl (sub_sub_cancel _ _))⟩
  · change 1 - (q : ℝ × ℝ).2 = 1 ↔ _
    constructor <;> intro h <;> linarith
  · change 1 - (q : ℝ × ℝ).2 = 0 ↔ _
    constructor <;> intro h <;> linarith

/-- The colour of a reversed coupon is the inverse of an isomorphism. -/
theorem mem_snd_reversedFigure_iff (F : ManifoldFigure r X)
    (w : (unitSquare → X) × Arrow (WeightModuleB r)) :
    w ∈ (reversedFigure F).2 ↔ ∃ e : w.2.right ≅ w.2.left, w.2.hom = e.inv ∧
      (w.1 ∘ exchangeBases, Arrow.mk e.hom) ∈ F.2 := by
  constructor
  · rintro ⟨q, V, W, e, hq, rfl⟩
    refine ⟨e, rfl, ?_⟩
    have h : (q ∘ exchangeBases) ∘ exchangeBases = q :=
      funext fun x => congrArg q (exchangeBases_bases x).2.2
    rwa [h]
  · rintro ⟨e, he, h⟩
    exact ⟨_, _, _, e, h, Prod.ext
      (funext fun x => congrArg w.1 (exchangeBases_bases x).2.2.symm) (congrArg Arrow.mk he)⟩

/-- Two reversals of the tangent vectors of a set of coloured points cancel. -/
theorem image_neg_neg (A : Set (Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x ×
    TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r))
    (f : (Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) →
      Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r)
    (hf : ∀ z, f z = ⟨z.1, -z.2.1, z.2.2⟩) : f '' (f '' A) = A := by
  rw [image_image]
  refine (image_congr fun z _ => ?_).trans (image_id A)
  rw [hf, hf]
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (neg_neg _) rfl))

/-- **Running the edges backwards twice gives the old figure**, if its coupons are coloured by
isomorphisms. -/
theorem reversedFigure_reversedFigure (F : ManifoldFigure r X) (hF : ∀ w ∈ F.2, IsIso w.2.hom) :
    reversedFigure (reversedFigure F) = F := by
  have hex (q : unitSquare → X) : (q ∘ exchangeBases) ∘ exchangeBases = q :=
    funext fun x => congrArg q (exchangeBases_bases x).2.2
  refine Prod.ext (image_neg_neg F.1 _ fun _ => rfl) (ext fun w => ?_)
  rw [mem_snd_reversedFigure_iff]
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨e', he', h'⟩ := (mem_snd_reversedFigure_iff _ _).1 h
    have h1 : e = e'.symm := Iso.ext he'
    have h2 : ((w.1 ∘ exchangeBases) ∘ exchangeBases, Arrow.mk e'.hom) = w :=
      Prod.ext (hex w.1) (congrArg Arrow.mk ((congrArg Iso.inv h1).symm.trans he.symm))
    exact h2 ▸ h'
  · intro hw
    have := hF w hw
    refine ⟨(asIso w.2.hom).symm, rfl, (mem_snd_reversedFigure_iff _ _).2
      ⟨asIso w.2.hom, rfl, ?_⟩⟩
    exact (Prod.ext (hex w.1) rfl : (_, Arrow.mk w.2.hom) = w).symm ▸ hw

/-- The reversal of figures commutes with the maps of 3-manifolds. -/
theorem map_reversedFigure (f : X → Y) (F : ManifoldFigure r X) :
    (reversedFigure F).map f = reversedFigure (F.map f) := by
  refine Prod.ext ?_ (ext fun w => ⟨?_, ?_⟩)
  · change (fun z => _) '' ((fun z => _) '' F.1) = (fun z => _) '' ((fun z => _) '' F.1)
    rw [image_image, image_image]
    refine image_congr fun z _ => Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
    exact map_neg (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f z.1) z.2.1
  · rintro ⟨_, ⟨q, V, W, e, hq, rfl⟩, rfl⟩
    exact ⟨f ∘ q, V, W, e, ⟨_, hq, rfl⟩, rfl⟩
  · rintro ⟨_, V, W, e, ⟨w, hw, h⟩, rfl⟩
    obtain ⟨rfl, h'⟩ := Prod.mk.inj h
    exact ⟨_, ⟨w.1, V, W, e, (Prod.ext rfl h' : w = (w.1, Arrow.mk e.hom)) ▸ hw, rfl⟩, rfl⟩

/-- The coupons of a reversed union. -/
theorem snd_reversedFigure_of_eq_union {F F₁ F₂ : ManifoldFigure r X} (h : F.2 = F₁.2 ∪ F₂.2) :
    (reversedFigure F).2 = (reversedFigure F₂).2 ∪ (reversedFigure F₁).2 := by
  ext w
  constructor
  · rintro ⟨q, V, W, e, hq, rfl⟩
    exact (h.le hq).symm.imp (fun hq => ⟨q, V, W, e, hq, rfl⟩) fun hq => ⟨q, V, W, e, hq, rfl⟩
  · rintro (⟨q, V, W, e, hq, rfl⟩ | ⟨q, V, W, e, hq, rfl⟩)
    · exact ⟨q, V, W, e, h.ge (Or.inr hq), rfl⟩
    · exact ⟨q, V, W, e, h.ge (Or.inl hq), rfl⟩

/-- **The bases of a reversed coupon**: the coupons of the reversed figure are the old coupons with
their two bases exchanged: the bottom base of the new coupon is the old top base. -/
theorem exists_base_eq_of_mem_reversedFigure (F : ManifoldFigure r X)
    {w' : (unitSquare → X) × Arrow (WeightModuleB r)} (h : w' ∈ (reversedFigure F).2) :
    ∃ w ∈ F.2, range w'.1 = range w.1 ∧
      w'.1 '' {q | (q : ℝ × ℝ).2 = 0} = w.1 '' {q | (q : ℝ × ℝ).2 = 1} ∧
      w'.2.left = w.2.right ∧ w'.2.right = w.2.left := by
  obtain ⟨q, V, W, e, hw, rfl⟩ := h
  have hs : Function.Surjective exchangeBases :=
    fun q => ⟨exchangeBases q, (exchangeBases_bases q).2.2⟩
  refine ⟨_, hw, hs.range_comp q, ?_, rfl, rfl⟩
  change (q ∘ exchangeBases) '' _ = _
  rw [image_comp]
  congr 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (exchangeBases_bases p).1.1.2 hp
  · exact fun hx => ⟨exchangeBases x, (exchangeBases_bases x).1.2.2 hx,
      (exchangeBases_bases x).2.2⟩

/-- Figures which are the same stay the same when their edges are run backwards. -/
theorem isSame_reversedFigure {F F' : ManifoldFigure r X} (h : F.IsSame F') :
    (reversedFigure F).IsSame (reversedFigure F') := by
  have key {F F' : ManifoldFigure r X}
      (h : ∀ w ∈ F.2, ∃ w' ∈ F'.2, w'.2 = w.2 ∧ IsSameCoupon w.1 w'.1) :
      ∀ w ∈ (reversedFigure F).2, ∃ w' ∈ (reversedFigure F').2,
        w'.2 = w.2 ∧ IsSameCoupon w.1 w'.1 := by
    rintro _ ⟨q, V, W, e, hq, rfl⟩
    obtain ⟨w', hw', h1, h2⟩ := h _ hq
    exact ⟨_, ⟨w'.1, V, W, e, (Prod.ext rfl h1 : w' = (w'.1, Arrow.mk e.hom)) ▸ hw', rfl⟩, rfl,
      BordismPresentation.ModularFunctor.isSameCoupon_comp_turnSquare h2⟩
  refine ⟨?_, key h.2.1, fun w hw => ?_⟩
  · change (fun z => _) '' F.1 = (fun z => _) '' F'.1
    rw [h.1]
  · obtain ⟨w', hw', h1, h2⟩ := key h.symm.2.1 w hw
    exact ⟨w', hw', h1.symm, h2.symm⟩

end Figure

variable [NeZero r] {S S' S'' : DecoratedSurface r}

section Relation

variable {M : DecoratedCobordism S S'} {M' : DecoratedCobordism S' S}
  {ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier}

/-- A reflection carries the points of the graph onto the points of the graph. -/
theorem image_support (hM : ∀ w ∈ M.graph.figure.2, IsIso w.2.hom)
    (hψ : IsBordismEquiv M.toBordismB.reverse M'.toBordismB ψ)
    (hfig : ((reversedFigure M.graph.figure).map ψ).IsSame M'.graph.figure) :
    ψ '' M.graph.support = M'.graph.support := by
  have hin : ψ '' (M.toBordismB.inEnd '' (MarkedPoint.pt '' S.marks)) =
      M'.toBordismB.outEnd '' (MarkedPoint.pt '' S.marks) := by
    rw [image_image]
    exact image_congr fun x _ => hψ.apply_outEnd x
  have hout : ψ '' (M.toBordismB.outEnd '' (MarkedPoint.pt '' S'.marks)) =
      M'.toBordismB.inEnd '' (MarkedPoint.pt '' S'.marks) := by
    rw [image_image]
    exact image_congr fun x _ => hψ.apply_inEnd x
  have h1 : Sigma.fst '' (reversedFigure M.graph.figure).1 = Sigma.fst '' M.graph.figure.1 := by
    change Sigma.fst '' ((fun z => _) '' M.graph.figure.1) = _
    rw [image_image]
  have h2 : (⋃ w ∈ (reversedFigure M.graph.figure).2, range w.1) =
      ⋃ w ∈ M.graph.figure.2, range w.1 := by
    refine Subset.antisymm (iUnion₂_subset fun w hw => ?_) (iUnion₂_subset fun w hw => ?_)
    · obtain ⟨w', hw', h, -⟩ := exists_base_eq_of_mem_reversedFigure _ hw
      exact h.le.trans (subset_biUnion_of_mem (u := fun w => range w.1) hw')
    · have := hM w hw
      have h : (w.1 ∘ exchangeBases, Arrow.mk (inv w.2.hom)) ∈ (reversedFigure M.graph.figure).2 :=
        ⟨w.1, _, _, asIso w.2.hom, hw, rfl⟩
      refine Subset.trans (Eq.ge ?_) (subset_biUnion_of_mem (u := fun w => range w.1) h)
      exact Function.Surjective.range_comp
        (fun q => ⟨exchangeBases q, (exchangeBases_bases q).2.2⟩) w.1
  have hmid : ψ '' (⋃ h, M.graph.chart h '' (M.graph.diagram.support ∩ openCube)) =
      ⋃ h, M'.graph.chart h '' (M'.graph.diagram.support ∩ openCube) := by
    rw [M.graph.iUnion_chart_image_support_eq, M'.graph.iUnion_chart_image_support_eq,
      ← hfig.points_eq, image_union, ManifoldFigure.fst_image_map,
      ManifoldFigure.iUnion_range_map, h1, h2]
  rw [CobordismGraph.support, CobordismGraph.support, image_union, image_union, hin, hout, hmid,
    union_right_comm]

/-- The class of a decorated cobordism, carried back from a reflection. -/
theorem isPullbackOn_symm (hM : ∀ w ∈ M.graph.figure.2, IsIso w.2.hom)
    (hψ : IsBordismEquiv M.toBordismB.reverse M'.toBordismB ψ)
    (hfig : ((reversedFigure M.graph.figure).map ψ).IsSame M'.graph.figure)
    (hcl : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ψ
      M.cohomologyClass M'.cohomologyClass) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ψ.symm
      M'.cohomologyClass M.cohomologyClass := by
  have hs := image_support hM hψ hfig
  refine hcl.symm ψ.symm.continuous ψ.apply_symm_apply
    (fun y hy hy' => hy (hs ▸ ⟨_, hy', ψ.apply_symm_apply y⟩)) ?_
  rintro y (⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩)
  · refine Or.inr ⟨x, hx, ?_⟩
    change M.toBordismB.outEnd x = ψ.symm y.1
    rw [← hxy]
    exact (ψ.symm_apply_apply _).symm.trans (congrArg ψ.symm (hψ.apply_inEnd x))
  · refine Or.inl ⟨x, hx, ?_⟩
    change M.toBordismB.inEnd x = ψ.symm y.1
    rw [← hxy]
    exact (ψ.symm_apply_apply _).symm.trans (congrArg ψ.symm (hψ.apply_outEnd x))

/-- **Reflecting twice gives the decorated cobordism back**: if `M'` is a reflection of `M`, then
`M` is a reflection of `M'`. -/
theorem isReflection_symm (h : IsReflection M M') : IsReflection M' M := by
  obtain ⟨hM, ψ, hψ, hfig, hcl, hw⟩ := h
  have hM' : ∀ w ∈ M'.graph.figure.2, IsIso w.2.hom := fun w hw => by
    obtain ⟨_, ⟨_, ⟨q, V, W, e, -, rfl⟩, rfl⟩, h, -⟩ := hfig.2.2 w hw
    rw [show w.2 = Arrow.mk e.inv from h]
    exact inferInstanceAs (IsIso e.inv)
  refine ⟨hM', ψ.symm, ⟨?_, hψ.symm.2.2, hψ.symm.2.1⟩, ?_, isPullbackOn_symm hM hψ hfig hcl, ?_⟩
  · have h := Manifold.Orientation.preserves_neg_neg_iff.2 hψ.symm.1
    exact M.toBordismB.orientation.neg_neg ▸ h
  · have h := (isSame_reversedFigure hfig).symm.map ψ.symm
    have hid : ψ.symm ∘ ψ = id := funext ψ.symm_apply_apply
    rw [← map_reversedFigure, reversedFigure_reversedFigure _ hM,
      ManifoldFigure.map_map ψ ψ.symm _ (fun _ _ => ψ.mdifferentiable (by simp) _)
        (fun _ _ => ψ.symm.mdifferentiable (by simp) _), hid, ManifoldFigure.map_id] at h
    exact h
  · rw [hw, neg_neg]

/-- **Reflections are unique up to diffeomorphism.** -/
theorem isDiffeomorphic_of_isReflection {M₁ M₂ : DecoratedCobordism S' S} (h₁ : IsReflection M M₁)
    (h₂ : IsReflection M M₂) : M₁.IsDiffeomorphic M₂ := by
  obtain ⟨hM, ψ, hψ, hfig, hcl, hw⟩ := h₁
  obtain ⟨-, φ, hφ, hfig', hcl', hw'⟩ := h₂
  refine ⟨ψ.symm.trans φ, hψ.symm.trans hφ, ?_, (isPullbackOn_symm hM hψ hfig hcl).trans hcl',
    hw.trans hw'.symm⟩
  have h := hfig.symm.map (ψ.symm.trans φ)
  rw [ManifoldFigure.map_map ψ (ψ.symm.trans φ) _ (fun z _ => ψ.mdifferentiable (by simp) _)
    fun z _ => (ψ.symm.trans φ).mdifferentiable (by simp) _] at h
  have he : (ψ.symm.trans φ) ∘ ψ = φ := funext fun x => congrArg φ (ψ.symm_apply_apply x)
  rw [he] at h
  exact h.trans hfig'

/-- **A decorated cobordism diffeomorphic to a reflection is a reflection.** -/
theorem isReflection_of_isDiffeomorphic {M₁ M₂ : DecoratedCobordism S' S} (h₁ : IsReflection M M₁)
    (h : M₁.IsDiffeomorphic M₂) : IsReflection M M₂ := by
  obtain ⟨hM, ψ, hψ, hfig, hcl, hw⟩ := h₁
  obtain ⟨φ, hφ, hfig', hcl', hw'⟩ := h
  refine ⟨hM, ψ.trans φ, hψ.trans hφ, ?_, hcl.trans hcl', hw'.symm.trans hw⟩
  have h := hfig.map φ
  rw [ManifoldFigure.map_map ψ φ _ (fun z _ => ψ.mdifferentiable (by simp) _)
    fun z _ => φ.mdifferentiable (by simp) _] at h
  exact h.trans hfig'

/-- **The coupons of a reflection have the inverse colours.** -/
theorem image_snd_figure_of_isReflection (h : IsReflection M M') :
    Prod.snd '' M'.graph.figure.2 = {f | ∃ e : f.right ≅ f.left,
      f.hom = e.inv ∧ Arrow.mk e.hom ∈ Prod.snd '' M.graph.figure.2} := by
  obtain ⟨-, ψ, -, hfig, -, -⟩ := h
  refine (CGP.DecoratedCobordism.Sanity.image_snd_eq_of_isSame hfig).symm.trans (ext fun f => ?_)
  constructor
  · rintro ⟨_, ⟨_, ⟨q, V, W, e, hq, rfl⟩, rfl⟩, rfl⟩
    exact ⟨e, rfl, _, hq, rfl⟩
  · rintro ⟨e, he, w, hw, h⟩
    exact ⟨_, ⟨_, ⟨w.1, _, _, e, (Prod.ext rfl h : w = (w.1, Arrow.mk e.hom)) ▸ hw, rfl⟩, rfl⟩,
      congrArg Arrow.mk he.symm⟩

/-- **The ribbons of a reflection have the old colours.** -/
theorem image_colour_of_isReflection (h : IsReflection M M') :
    (fun z => z.2.2.2) '' M'.graph.figure.1 = (fun z => z.2.2.2) '' M.graph.figure.1 := by
  obtain ⟨-, ψ, -, hfig, -, -⟩ := h
  rw [← hfig.1]
  change (fun z => _) '' ((fun z => _) '' ((fun z => _) '' M.graph.figure.1)) = _
  rw [image_image, image_image]

end Relation

section Existence

/-- Isomorphisms which are equal as arrows have inverses which are equal as arrows. -/
theorem arrow_mk_inv_eq {C : Type*} [Category* C] {f g : Arrow C} (h : f = g) (e : f.left ≅ f.right)
    (he : e.hom = f.hom) (e' : g.left ≅ g.right) (he' : e'.hom = g.hom) :
    Arrow.mk e.inv = Arrow.mk e'.inv := by
  subst h
  rw [Iso.ext (he.trans he'.symm)]

variable (M : DecoratedCobordism S S') [∀ c, IsIso (M.graph.diagram.colouring.coupon c)]

/-- The graph of a decorated cobordism read backwards is the reversed graph. -/
theorem figure_turnGraph :
    (turnGraph M.graph fun c => inv (M.graph.diagram.colouring.coupon c)).figure =
      reversedFigure M.graph.figure := by
  refine Prod.ext (fst_figure_turnGraph M.graph _)
    ((snd_figure_turnGraph M.graph _).trans (ext fun w => ⟨?_, ?_⟩))
  · rintro ⟨h, c, rfl⟩
    exact ⟨_, _, _, asIso (M.graph.diagram.colouring.coupon c),
      (M.graph.mem_figure_snd_iff _).2 ⟨h, _, ⟨c, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨q, V, W, e, hq, rfl⟩
    obtain ⟨h, _, ⟨c, rfl⟩, hc⟩ := (M.graph.mem_figure_snd_iff _).1 hq
    obtain ⟨rfl, hc'⟩ := Prod.mk.inj hc
    exact ⟨h, c, Prod.ext rfl
      (arrow_mk_inv_eq hc'.symm e rfl (asIso (M.graph.diagram.colouring.coupon c)) rfl)⟩

/-- **Existence of reflections.**  A decorated cobordism has a reflection if its coupons are
coloured by isomorphisms and its components which do not meet the outgoing end are admissible. -/
theorem isReflection_turn (hM : ∀ x, Disjoint (connectedComponent x) (range M.toBordismB.outEnd) →
    IsAdmissibleAt M x) :
    IsReflection M (turn M (fun c => inv (M.graph.diagram.colouring.coupon c)) hM) := by
  refine ⟨fun w hw => ?_, Diffeomorph.refl _ _ _, ⟨fun x => Manifold.Orientation.preservesAt_id _ x,
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩,
    .of_eq ((ManifoldFigure.map_id _).trans (figure_turnGraph M).symm),
    isPullbackOn_turnComplement M.graph _ M.cohomologyClass, rfl⟩
  obtain ⟨h, _, ⟨c, rfl⟩, rfl⟩ := (M.graph.mem_figure_snd_iff w).1 hw
  exact inferInstanceAs (IsIso (M.graph.diagram.colouring.coupon c))

end Existence

section Gluing

/-- A class of the complement of a set is a class of the complement of any equal set. -/
theorem exists_isPullbackOn_id {X : Type} [TopologicalSpace X] {P P' : Set X} (h : P' = P)
    {B : Set ↥Pᶜ} {B' : Set ↥P'ᶜ} (hB : ∀ x hx hx', (⟨x, hx'⟩ : ↥P'ᶜ) ∈ B' ↔ (⟨x, hx⟩ : ↥Pᶜ) ∈ B)
    (c : relativeCohomology ℤ ↥Pᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) B 1) :
    ∃ c' : relativeCohomology ℤ ↥P'ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) B' 1,
      relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id c c' := by
  subst h
  obtain rfl : B' = B := ext fun x => hB x.1 x.2 x.2
  have hid : MapsTo (ContinuousMap.id ↥P'ᶜ) B' B' := fun _ h => h
  exact ⟨c, ContinuousMap.id _, hid, fun _ => rfl, by
    rw [relativeCohomology.map_id, LinearMap.id_apply]⟩

/-- A map which keeps the base points keeps the parts of a set which lie over a given set. -/
theorem sep_image_eq {X : Type} {T : X → Type*} (f : (Σ x, T x) → Σ x, T x)
    (hf : ∀ z, (f z).1 = z.1) (K : Set X) {A B B' : Set (Σ x, T x)}
    (h : {z ∈ A | z.1 ∉ K} = B ∪ B') :
    {z ∈ f '' A | z.1 ∉ K} = f '' B ∪ f '' B' := by
  rw [← image_union, ← h]
  ext z
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hz'⟩
    exact ⟨z, ⟨hz, hf z ▸ hz'⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, (hf z).symm ▸ hz'⟩

variable {M₁ : DecoratedCobordism S S'} {M₂ : DecoratedCobordism S' S''}
  {X : DecoratedCobordism S S''} [∀ c, IsIso (M₁.graph.diagram.colouring.coupon c)]
  [∀ c, IsIso (M₂.graph.diagram.colouring.coupon c)]
  [∀ c, IsIso (X.graph.diagram.colouring.coupon c)]

/-- **The reflection of a composition is the composition of the reflections** in the other order.
The weights of a composition are corrected by a Maslov index, which changes its sign when its three
subspaces are read backwards. -/
theorem isGluing_turn (h : M₁.IsGluing M₂ X)
    (h₁ : ∀ x, Disjoint (connectedComponent x) (range M₁.toBordismB.outEnd) → IsAdmissibleAt M₁ x)
    (h₂ : ∀ x, Disjoint (connectedComponent x) (range M₂.toBordismB.outEnd) → IsAdmissibleAt M₂ x)
    (hX : ∀ x, Disjoint (connectedComponent x) (range X.toBordismB.outEnd) → IsAdmissibleAt X x) :
    (turn M₂ (fun c => inv (M₂.graph.diagram.colouring.coupon c)) h₂).IsGluing
      (turn M₁ (fun c => inv (M₁.graph.diagram.colouring.coupon c)) h₁)
      (turn X (fun c => inv (X.graph.diagram.colouring.coupon c)) hX) := by
  obtain ⟨j₁, j₂, hj, hsupp, hfig, hfig', ⟨c, hc₁, hc₂, hc⟩, β, hβ, hw⟩ := h
  have hseam : j₂ ∘ M₂.toBordismB.inEnd = j₁ ∘ M₁.toBordismB.outEnd :=
    funext fun y => ((hj.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩).symm
  have e₁ := (congrArg (ManifoldFigure.map j₁) (figure_turnGraph M₁)).trans
    (map_reversedFigure j₁ M₁.graph.figure)
  have e₂ := (congrArg (ManifoldFigure.map j₂) (figure_turnGraph M₂)).trans
    (map_reversedFigure j₂ M₂.graph.figure)
  refine ⟨j₂, j₁, hj.reverse, ?_, ?_, ?_, ?_, β, hβ, ?_⟩
  · exact (support_turnGraph X.graph _).trans (hsupp.trans ((union_comm _ _).trans
      (congrArg₂ (· ∪ ·) (congrArg (j₂ '' ·) (support_turnGraph M₂.graph _).symm)
        (congrArg (j₁ '' ·) (support_turnGraph M₁.graph _).symm))))
  · refine Eq.trans ?_ (congrArg₂ (· ∪ ·) (congrArg Prod.fst e₂) (congrArg Prod.fst e₁)).symm
    refine Eq.trans ?_ ((sep_image_eq (fun z => ⟨z.1, -z.2.1, z.2.2⟩) (fun _ => rfl) _ hfig).trans
      (union_comm _ _))
    rw [← hseam]
    exact ext fun z => and_congr_left fun _ =>
      Set.ext_iff.1 (congrArg Prod.fst (figure_turnGraph X)) z
  · refine (congrArg Prod.snd (figure_turnGraph X)).trans (Eq.trans ?_
      (congrArg₂ (· ∪ ·) (congrArg Prod.snd e₂) (congrArg Prod.snd e₁)).symm)
    exact snd_reversedFigure_of_eq_union hfig'
  · obtain ⟨c', hc'⟩ := exists_isPullbackOn_id (support_turnGraph X.graph fun c =>
        inv (X.graph.diagram.colouring.coupon c))
      (B := X.graph.basePoints ∪ Subtype.val ⁻¹' ((j₁ ∘ M₁.toBordismB.outEnd) '' range S'.base))
      (B' := (turnGraph X.graph fun c => inv (X.graph.diagram.colouring.coupon c)).basePoints ∪
        Subtype.val ⁻¹' ((j₂ ∘ M₂.toBordismB.inEnd) '' range S'.base)) (fun x _ _ =>
          or_congr or_comm (Set.ext_iff.1 (congrArg (· '' range S'.base) hseam) x)) c
    exact ⟨c', ((isPullbackOn_turn M₂ _ h₂).trans hc₂).trans hc',
      ((isPullbackOn_turn M₁ _ h₁).trans hc₁).trans hc',
      ((isPullbackOn_turn X _ hX).trans hc).trans hc'⟩
  · have : FiniteDimensional ℝ (singularCohomologyB ℝ S'.surface.carrier ℝ 1) :=
      singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
    obtain ⟨βS, hβS, hS⟩ := S.isLagrangian
    obtain ⟨βS'', hβS'', hS''⟩ := S''.isLagrangian
    have h := FloerTheory.AbsoluteGrading.maslovIndexB_reverse hβ.isAlt
      (isLagrangianB_pushLagrangian M₁.toBordismB hβS hβ hS) (S'.isLagrangian.of_isCupPairing hβ)
      (isLagrangianB_pushLagrangian M₂.toBordismB.reverse hβS'' hβ hS'')
    change -X.weight = -M₂.weight + -M₁.weight -
      β.maslovIndexB (M₂.toBordismB.reverse.pushLagrangian S''.lagrangian) S'.lagrangian
        (M₁.toBordismB.pushLagrangian S.lagrangian)
    rw [h, hw]
    change _ = -M₂.weight + -M₁.weight - -β.maslovIndexB
      (M₁.toBordismB.pushLagrangian S.lagrangian) S'.lagrangian
        (M₂.toBordismB.pullLagrangian S''.lagrangian)
    ring

end Gluing

section Cylinder

variable {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}

omit [NeZero r] in
/-- The vertical ribbons over the marked points of a surface, run backwards, are the vertical
ribbons over those of any surface with the same marked points, read from above. -/
theorem reversedFigure_verticalFigure {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (hmarks : MarkedPoint.map f '' S.marks = S'.marks)
    (j : ℝ → S'.surface.carrier → X)
    (hj₁ : ∀ p ∈ S'.marks, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) t)
    (hj₂ : ∀ p ∈ S'.marks, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (j t) p.pt) :
    reversedFigure (verticalFigure S' j) = verticalFigure S fun t x => j (1 - t) (f x) := by
  have h1 (s : Bool) (a : ℝ) (v : EuclideanSpace ℝ (Fin (2 + 1))) :
      -((a * if s then 1 else -1) • v) = (a * if s then 1 else -1) • -v := (smul_neg _ _).symm
  have h2 (b c : ℝ) (u v : EuclideanSpace ℝ (Fin (2 + 1))) :
      b • u + c • v = b • u + (-c) • -v := by
    rw [smul_neg, neg_smul, neg_neg]
  have hI {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 1 - t ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have key (p : MarkedPoint r S.surface) (hp : p ∈ S.marks) (t u : ℝ) (hu : 1 - t = u)
      (ht : t ∈ Ioo (0 : ℝ) 1) (a b c : ℝ) :
      (⟨j u (f p.pt),
        -((a * if p.positive then 1 else -1) •
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s (f p.pt)) u 1),
        b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j u) (f p.pt) (-(MarkedPoint.map f p).vec) +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s (f p.pt)) u 1, p.colour⟩ :
        Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) =
      ⟨j (1 - t) (f p.pt),
        (a * if p.positive then 1 else -1) •
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j (1 - s) (f p.pt)) t 1,
        b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => j (1 - t) (f x)) p.pt (-p.vec) +
          (-c) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j (1 - s) (f p.pt)) t 1, p.colour⟩ := by
    subst hu
    have hp' : MarkedPoint.map f p ∈ S'.marks := hmarks ▸ mem_image_of_mem _ hp
    have e1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j (1 - s) (f p.pt)) t 1 :
        EuclideanSpace ℝ (Fin (2 + 1))) =
          -mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s (f p.pt)) (1 - t) 1 := by
      have hd : HasFDerivAt (fun s : ℝ => 1 - s) (-ContinuousLinearMap.id ℝ ℝ) t :=
        (hasFDerivAt_id t).const_sub 1
      refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L 1)
        (mfderiv_comp t (hj₁ _ hp' (1 - t) (hI ht)) hd.differentiableAt.mdifferentiableAt)).trans ?_
      refine (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s (f p.pt)) (1 - t))
        (?_ : _ = -(1 : ℝ))).trans (map_neg _ _)
      rw [mfderiv_eq_fderiv, hd.fderiv]
      rfl
    have e2 : (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => j (1 - t) (f x)) p.pt (-p.vec) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
          mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j (1 - t)) (f p.pt) (-(MarkedPoint.map f p).vec) :=
      (congrArg (fun L => L (-p.vec)) (mfderiv_comp p.pt (hj₂ _ hp' (1 - t) (hI ht))
        (f.mdifferentiable (by simp) p.pt))).trans (congrArg _ (map_neg _ _))
    refine MarkDiscs.figurePoint_ext rfl ?_ ?_ _
    · exact (h1 _ _ _).trans (congrArg (_ • ·) e1.symm)
    · exact (h2 _ _ _ _).trans (congrArg₂ (b • · + (-c) • ·) e2.symm e1.symm)
  refine Prod.ext (ext fun z => ⟨?_, ?_⟩) (eq_empty_iff_forall_notMem.2 ?_)
  · rintro ⟨_, ⟨p', hp', t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hmarks.symm ▸ hp'
    exact ⟨p, hp, 1 - t, hI ht, a, ha, b, hb, -c, key p hp (1 - t) t (by ring) (hI ht) a b c⟩
  · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨MarkedPoint.map f p, hmarks ▸ mem_image_of_mem _ hp, 1 - t, hI ht, a, ha, b, hb, -c,
      rfl⟩, (key p hp t _ rfl ht a b (-c)).trans ?_⟩
    exact MarkDiscs.figurePoint_ext rfl rfl (congrArg (_ + · • _) (neg_neg c)) _
  · rintro w ⟨q, V, W, e, hq, -⟩
    exact hq

/-- **The reflection of a cylinder is a cylinder**: a reflection of a mapping cylinder of a
diffeomorphism `f` of decorated surfaces from `S` to `S'` is a mapping cylinder of the inverse of
`f`, from `S'` to `S`. -/
theorem isMappingCylinder_of_isReflection
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    (hmarks : MarkedPoint.map f '' S.marks = S'.marks) (hbase : f '' range S.base = range S'.base)
    {M : DecoratedCobordism S S'} {M' : DecoratedCobordism S' S} (h : M.IsMappingCylinder f)
    (h' : IsReflection M M') : M'.IsMappingCylinder f.symm := by
  have hclass := h.isPullbackOn
  obtain ⟨ψ, ⟨ho, ε, hε, hin, hout⟩, hfig, hcl, hw⟩ := h
  obtain ⟨hM, φ, hφ, hfig', hcl', hw'⟩ := h'
  obtain ⟨ho', ⟨δ, hδ, hin'⟩, δ', hδ', hout'⟩ := id hφ
  let E : (Icc (0 : ℝ) 1 × S'.surface.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 2), (𝓡∂ 1).prod (𝓡 2)⟯
      (Icc (0 : ℝ) 1 × S.surface.carrier) := intervalFlip.prodCongr f.symm
  refine ⟨(φ.symm.trans ψ).trans E, ⟨?_, min ε (min δ δ'), lt_min hε (lt_min hδ hδ'),
    fun p hp => ?_, fun p hp => ?_⟩, ?_, ?_, ?_⟩
  · have h : (-(Manifold.Orientation.icc 0 1).prod S'.surface.orientation).Preserves
        ((Manifold.Orientation.icc 0 1).prod S.surface.orientation) E := by
      have h := reverses_intervalFlip.prodMap hf.diffeomorph_symm
        (intervalFlip.mdifferentiable (by simp)) (f.symm.mdifferentiable (by simp))
      rw [Manifold.Orientation.neg_prod] at h
      exact ((Manifold.Orientation.icc 0 1).prod S.surface.orientation).neg_neg ▸
        Manifold.Orientation.preserves_neg_neg_iff.2 h
    exact (ho'.diffeomorph_symm.diffeomorph_trans
      (Manifold.Orientation.preserves_neg_neg_iff.2 ho)).diffeomorph_trans h
  · have h : φ.symm (M'.toBordismB.inCollar p) = M.toBordismB.outCollar p := by
      rw [← hin' p (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _)))]
      exact φ.symm_apply_apply _
    change 1 - ((ψ (φ.symm (M'.toBordismB.inCollar p))).1 : ℝ) = _ ∧
      f.symm (ψ (φ.symm (M'.toBordismB.inCollar p))).2 = _
    rw [h, (hout p (hp.trans_le (min_le_left _ _))).1, (hout p (hp.trans_le (min_le_left _ _))).2,
      sub_sub_cancel]
    exact ⟨rfl, rfl⟩
  · have h : φ.symm (M'.toBordismB.outCollar p) = M.toBordismB.inCollar p := by
      rw [← hout' p (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))]
      exact φ.symm_apply_apply _
    change 1 - ((ψ (φ.symm (M'.toBordismB.outCollar p))).1 : ℝ) = _ ∧
      f.symm (ψ (φ.symm (M'.toBordismB.outCollar p))).2 = _
    rw [h, (hin p (hp.trans_le (min_le_left _ _))).1, (hin p (hp.trans_le (min_le_left _ _))).2]
    exact ⟨rfl, f.symm_apply_apply _⟩
  · have hd₁ : ∀ p ∈ S'.marks, ∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun s => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one s, p.pt)) t := fun p _ t ht =>
      ((ψ.symm.contMDiff.contMDiffAt.comp t ((contMDiffAt_projIcc_prodMk ht p.pt).comp t
        (contMDiffAt_id.prodMk contMDiffAt_const))).mdifferentiableAt (by simp))
    have hd₂ : ∀ p ∈ S'.marks, ∀ t ∈ Ioo (0 : ℝ) 1, MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1))
        (fun x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)) p.pt := fun p _ t ht =>
      ((ψ.symm.contMDiff.contMDiffAt.comp p.pt ((contMDiffAt_projIcc_prodMk ht p.pt).comp p.pt
        (contMDiffAt_const.prodMk contMDiffAt_id))).mdifferentiableAt (by simp))
    have hφd : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) φ := φ.mdifferentiable (by simp)
    rw [hfig, map_reversedFigure, verticalFigure_map S' _ φ (fun _ _ _ _ => hφd _) hd₁ hd₂,
      reversedFigure_verticalFigure hmarks
        (fun t x => φ (ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)))
        (fun p hp t ht => (hφd _).comp t (hd₁ p hp t ht))
        fun p hp t ht => (hφd _).comp p.pt (hd₂ p hp t ht)] at hfig'
    refine (Prod.ext hfig'.1.symm (eq_empty_iff_forall_notMem.2 fun w hw =>
      (hfig'.2.2 w hw).elim fun _ h => h.1) : M'.graph.figure = verticalFigure S _).trans ?_
    exact congrArg (verticalFigure S) (funext fun t => funext fun x =>
      congrArg (fun u => φ (ψ.symm (u, f x))) (unitInterval.symm_projIcc t).symm)
  · refine ((isPullbackOn_symm hM hφ hfig' hcl').trans hcl).trans (hclass.symm f.symm.continuous
      f.apply_symm_apply (fun y hy hy' => hy ?_) fun y hy => ?_)
    · obtain ⟨p, hp, h⟩ := hy'
      exact ⟨MarkedPoint.map f p, hmarks ▸ mem_image_of_mem _ hp,
        (congrArg f h).trans (f.apply_symm_apply y)⟩
    · obtain ⟨x, hx, h⟩ := hbase.ge hy
      have e : f.symm y.1 = x := (congrArg f.symm h).symm.trans (f.symm_apply_apply x)
      exact (congrArg (· ∈ range S.base) e).mpr hx
  · rw [hw', hw, neg_zero]

/-- A graph without coupons in its figure has no coupons. -/
theorem coupons_eq_zero {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W) (h : T.figure.2 = ∅) :
    T.diagram.graph.coupons = 0 := by
  by_contra h0
  let c : Fin T.diagram.graph.coupons := ⟨0, Nat.pos_of_ne_zero h0⟩
  have hq : ((0, 0) : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have hN : T.nhd.Nonempty := ⟨_, T.support_subset_nhd
    ⟨Or.inr (mem_iUnion.2 ⟨c, _, hq, rfl⟩), T.diagram.plaque_mem_openCube c _ hq⟩⟩
  exact h.le ((T.mem_figure_snd_iff _).2 ⟨hN, _, ⟨c, rfl⟩, rfl⟩)

/-- **The reflections of a cylinder**: the reflections of a mapping cylinder of a diffeomorphism `f`
of decorated surfaces are exactly the mapping cylinders of the inverse of `f`.  In particular the
reflections of the identity of `S` are the identity of `S`. -/
theorem isReflection_iff_isMappingCylinder
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    (hmarks : MarkedPoint.map f '' S.marks = S'.marks) (hbase : f '' range S.base = range S'.base)
    {M : DecoratedCobordism S S'} (h : M.IsMappingCylinder f) (M' : DecoratedCobordism S' S) :
    IsReflection M M' ↔ M'.IsMappingCylinder f.symm := by
  refine ⟨isMappingCylinder_of_isReflection hf hmarks hbase h, fun h' => ?_⟩
  obtain ⟨ψ, hψ, hfig, -⟩ := id h
  have hc : ∀ c, IsIso (M.graph.diagram.colouring.coupon c) := fun c =>
    (Fin.cast (coupons_eq_zero M.graph (congrArg Prod.snd hfig)) c).elim0
  have h1 := isReflection_turn M fun x hx => by
    refine absurd hx (not_disjoint_iff.2 ⟨_, ?_, mem_range_self (ψ x).2⟩)
    have hconn : IsPreconnected (ψ.symm '' ((univ : Set (Icc (0 : ℝ) 1)) ×ˢ {(ψ x).2})) :=
      (isPreconnected_univ.prod isPreconnected_singleton).image _ ψ.symm.continuous.continuousOn
    exact hconn.subset_connectedComponent ⟨ψ x, ⟨mem_univ _, rfl⟩, ψ.symm_apply_apply x⟩
      ⟨ψ (M.toBordismB.outEnd (ψ x).2), ⟨mem_univ _, (hψ.apply_outEnd _).2⟩, ψ.symm_apply_apply _⟩
  exact isReflection_of_isDiffeomorphic h1
    ((isMappingCylinder_of_isReflection hf hmarks hbase h h1).isDiffeomorphic h')

end Cylinder

section Pants

open BordismPresentation.ModularFunctor (turnVec turnVec_apply turnVec_turnVec)

omit [NeZero r] in
/-- A planar ribbon reflected in the horizontal plane and run backwards. -/
theorem image_planarRibbon (J : Set ℝ) {γ γ' : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ)
    (h : ∀ s, γ' s = turnVec (γ (1 - s))) (V : WeightModuleB r) :
    (fun z => (turnVec z.1, -turnVec z.2.1, turnVec z.2.2.1, z.2.2.2)) '' planarRibbon J γ V =
      planarRibbon ((fun s => 1 - s) ⁻¹' J) γ' V := by
  have hd : ∀ s, deriv γ' s = -turnVec (deriv γ (1 - s)) := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have h2 := turnVec.hasFDerivAt.comp_hasDerivAt s
      ((hγ (1 - s)).hasDerivAt.scomp s h1)
    rw [funext h]
    refine h2.deriv.trans ?_
    rw [neg_one_smul, map_neg]
  have key (s a b c : ℝ) : (turnVec (γ s), -turnVec (a • deriv γ s),
      turnVec (b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • deriv γ s), V) =
      (γ' (1 - s), a • deriv γ' (1 - s),
        b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + (-c) • deriv γ' (1 - s), V) := by
    rw [hd, h, sub_sub_cancel, map_add, map_smul, map_smul, map_smul, smul_neg, smul_neg, neg_smul,
      neg_neg, turnVec_apply (0, -1, 0), neg_zero]
  ext z
  constructor
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨1 - s, by rwa [mem_preimage, sub_sub_cancel], a, ha, b, hb, -c, key s a b c⟩
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨1 - s, hs, a, ha, b, hb, -c, rfl⟩, (key (1 - s) a b (-c)).trans ?_⟩
    rw [sub_sub_cancel, neg_neg]

/-- The figure of the source's cobordism `P_{k+l}^{k,l}`, for `j = k + l`, in the plane of second
coordinate `0`: three ribbons coloured by `V_0` on the first axis; a square coupon between the
heights `-3` and `-2`, coloured by the isomorphism `σ^j → σ^k ⊗ σ^l`; a ribbon coloured by `σ^j`
from the bottom of the outer sphere to the bottom base of the coupon; and ribbons coloured by `σ^k`
and `σ^l` from the top base of the coupon to the bottoms of the two inner spheres. -/
noncomputable def copantsFigure (k l j : ℤ) (h : j = k + l) : Figure (WeightModuleB r) :=
  (planarRibbon (Ioo 0 1) (fun s => (-4 + s, 0, 0)) (typicalModule r 0) ∪
      planarRibbon (Ioo 0 1) (fun s => (-1 + 2 * s, 0, 0)) (typicalModule r 0) ∪
      planarRibbon (Ioo 0 1) (fun s => (3 + s, 0, 0)) (typicalModule r 0) ∪
      planarRibbon (Ico 0 1)
        (fun s => (-2 + 3 / 2 * smoothStep (1 / 3) (2 / 3) (1 - s), 0, -2 + s)) (sigmaModule r k) ∪
      planarRibbon (Ico 0 1)
        (fun s => (2 - 3 / 2 * smoothStep (1 / 3) (2 / 3) (1 - s), 0, -2 + s)) (sigmaModule r l) ∪
      planarRibbon (Ioc 0 1) (fun s => (0, 0, -4 + s)) (sigmaModule r j),
    {(unitSquare.domRestrict fun q => (-1 + 2 * q.1, 0, -3 + q.2),
      Arrow.mk (WeightModuleB.sigmaTensorIso k l j h).inv)})

omit [NeZero r] in
/-- The picture in space of a figure with its edges run backwards, reflected in a horizontal
plane. -/
theorem image_reversedFigure {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {ι : X → ℝ × ℝ × ℝ}
    (hι : MDifferentiable (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι) (F : ManifoldFigure r X) :
    (reversedFigure F).image (turnVec ∘ ι) =
      ((fun z => (turnVec z.1, -turnVec z.2.1, turnVec z.2.2.1, z.2.2.2)) '' (F.image ι).1,
        {w | ∃ (q : unitSquare → ℝ × ℝ × ℝ) (V W : WeightModuleB r) (e : V ≅ W),
          (q, Arrow.mk e.hom) ∈ (F.image ι).2 ∧
            w = (turnVec ∘ q ∘ exchangeBases, Arrow.mk e.inv)}) := by
  have hd (x : X) (v : TangentSpace (𝓡∂ (2 + 1)) x) :
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (turnVec ∘ ι) x v =
        turnVec (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι x v) := by
    rw [mfderiv_comp x turnVec.differentiableAt.mdifferentiableAt (hι x), mfderiv_eq_fderiv,
      turnVec.fderiv]
    rfl
  refine Prod.ext ?_ (ext fun w => ⟨?_, ?_⟩)
  · change (fun z => _) '' ((fun z => _) '' F.1) = (fun z => _) '' ((fun z => _) '' F.1)
    rw [image_image, image_image]
    refine image_congr fun z _ => Prod.ext rfl (Prod.ext ?_ (Prod.ext (hd _ _) rfl))
    exact (hd _ _).trans ((congrArg turnVec (map_neg _ _)).trans (map_neg _ _))
  · rintro ⟨_, ⟨q, V, W, e, hq, rfl⟩, rfl⟩
    exact ⟨ι ∘ q, V, W, e, ⟨_, hq, rfl⟩, rfl⟩
  · rintro ⟨_, V, W, e, ⟨w, hw, h⟩, rfl⟩
    obtain ⟨rfl, h'⟩ := Prod.mk.inj h
    exact ⟨_, ⟨w.1, V, W, e, (Prod.ext rfl h' : w = (w.1, Arrow.mk e.hom)) ▸ hw, rfl⟩, rfl⟩

/-- **Real example, the pants of the source**: the pants `P_{k,l}^{k+l}` from `Ŝ_k ⊔ Ŝ_l` to
`Ŝ_{k+l}` has a reflection, the source's cobordism `P_{k+l}^{k,l}` from `Ŝ_{k+l}` to `Ŝ_k ⊔ Ŝ_l`.
It is the same region of space, reflected in the plane `z = 0` with its graph and with the
parametrisation of its boundary; the edges of the graph are run backwards, and the coupon
`σ^k ⊗ σ^l → σ^{k+l}` is replaced by `σ^{k+l} → σ^k ⊗ σ^l`. -/
theorem exists_isReflection_isPants {k l j : ℤ} (h : j = k + l) (hk : k ≠ 0) (hl : l ≠ 0)
    (hj : j ≠ 0) :
    ∃ (M : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j))
      (M' : DecoratedCobordism (sphere r j) ((sphere r k).sum (sphere r l)))
      (ι : M'.toBordismB.carrier → ℝ × ℝ × ℝ),
      M.IsPants k l j h ∧ IsReflection M M' ∧ IsSpaceModel M'.toBordismB ι pantsRegion ∧
      (∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        ι (M'.toBordismB.inEnd x) = turnVec (spherePoint 0 4 x) ∧
        ι (M'.toBordismB.outEnd (Sum.inl x)) = turnVec (spherePoint (-2) 1 x) ∧
        ι (M'.toBordismB.outEnd (Sum.inr x)) = turnVec (spherePoint 2 1 x)) ∧
      M'.graph.figure.image ι = copantsFigure k l j h ∧ M'.weight = 0 := by
  obtain ⟨M, hM⟩ := CGP.Pants.exists_isPants r k l j h
  have hc : ∀ c, IsIso (M.graph.diagram.colouring.coupon c) := fun c => by
    have h1 := CGP.PantsSanity.isIso_pantsCoupon (r := r) k l j h
    rw [← (CGP.PantsSanity.coupon_of_isPants hM).2 c] at h1
    exact h1
  obtain ⟨ι, ⟨hι, hinj, hrange, hor⟩, ⟨ε, hε, hend⟩, hfig, -, hw⟩ := id hM
  have hpre : PreconnectedSpace M.toBordismB.carrier := ⟨by
    rw [← (hι.continuous.isClosedEmbedding hinj).isInducing.isPreconnected_image, image_univ,
      hrange]
    exact CGP.Pants.Model.isPreconnected_region⟩
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hend' := hend (Manifold.halfLineMk 0) (h0.trans_lt hε)
  rw [h0, add_zero, sub_zero] at hend'
  refine ⟨M, _, turnVec ∘ ι, hM, isReflection_turn M fun x hx => ?_, ⟨?_, ?_, ?_, ?_⟩,
    fun x => ⟨congrArg turnVec (hend' x).2.2, congrArg turnVec (hend' x).1,
      congrArg turnVec (hend' x).2.1⟩, ?_, (congrArg Neg.neg hw).trans neg_zero⟩
  · obtain ⟨y⟩ : Nonempty (ClosedOrientedManifold.sphere 2).carrier := ⟨CGP.rightPole⟩
    refine absurd hx (not_disjoint_iff.2 ⟨M.toBordismB.outEnd y, ?_, mem_range_self y⟩)
    exact (PreconnectedSpace.connectedComponent_eq_univ x).symm ▸ mem_univ _
  · exact turnVec.contDiff.contMDiff.comp hι
  · exact (Function.LeftInverse.injective turnVec_turnVec).comp hinj
  · refine (range_comp turnVec ι).trans ?_
    rw [hrange, Function.Involutive.image_eq_preimage_symm turnVec_turnVec]
    ext p
    simp only [pantsRegion, mem_preimage, mem_ofPred_eq, turnVec_apply, neg_sq]
  · intro x
    have h := (preservesAt_turnVec (ι x)).neg
    rw [Manifold.Orientation.neg_neg] at h
    exact h.comp (hor x).neg turnVec.differentiableAt.mdifferentiableAt
      (hι.mdifferentiable (by simp) x)
  · refine (congrArg (ManifoldFigure.image (turnVec ∘ ι)) (figure_turnGraph M)).trans
      ((image_reversedFigure (hι.mdifferentiable (by simp)) _).trans ?_)
    rw [hfig]
    have hif {P : Prop} (hP : P) (A : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ×
        WeightModuleB r)) : {z | P ∧ z ∈ A} = A := ext fun _ => and_iff_right hP
    have hsmooth : Differentiable ℝ (smoothStep (1 / 3) (2 / 3)) :=
      (contDiff_smoothStep _ _).differentiable (by simp)
    have hIoo : (fun s : ℝ => 1 - s) ⁻¹' Ioo 0 1 = Ioo 0 1 := by simp
    have hIoc : (fun s : ℝ => 1 - s) ⁻¹' Ioc 0 1 = Ico 0 1 := by simp
    have hIco : (fun s : ℝ => 1 - s) ⁻¹' Ico 0 1 = Ioc 0 1 := by simp
    have hcoupon : pantsCoupon (r := r) k l j h =
        Arrow.mk (WeightModuleB.sigmaTensorIso k l j h).hom := by
      simp [pantsCoupon, hk, hl, hj]
    have hsquare : turnVec ∘ (unitSquare.domRestrict fun q => (-1 + 2 * q.1, 0, 2 + q.2)) ∘
        exchangeBases = unitSquare.domRestrict fun q => (-1 + 2 * q.1, 0, -3 + q.2) :=
      funext fun q => Prod.ext rfl (Prod.ext rfl (by
        change -(2 + (1 - (q : ℝ × ℝ).2)) = -3 + (q : ℝ × ℝ).2
        ring))
    refine Prod.ext ?_ (ext fun w => ⟨?_, ?_⟩)
    · simp only [pantsFigure, copantsFigure, hif hk, hif hl, hif hj, image_union]
      refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·)
        (congrArg₂ (· ∪ ·) ?_ ?_) ?_) ?_) ?_) ?_
      · refine (image_planarRibbon _ (by fun_prop) (fun s => ?_) _).trans
          (congrArg (planarRibbon · _ _) hIoo)
        ext <;> simp [turnVec_apply]; ring
      · refine (image_planarRibbon _ (by fun_prop) (fun s => ?_) _).trans
          (congrArg (planarRibbon · _ _) hIoo)
        ext <;> simp [turnVec_apply]; ring
      · refine (image_planarRibbon _ (by fun_prop) (fun s => ?_) _).trans
          (congrArg (planarRibbon · _ _) hIoo)
        ext <;> simp [turnVec_apply]; ring
      · refine (image_planarRibbon _ (by fun_prop) (fun s => ?_) _).trans
          (congrArg (planarRibbon · _ _) hIoc)
        ext <;> simp [turnVec_apply]; ring
      · refine (image_planarRibbon _ (by fun_prop) (fun s => ?_) _).trans
          (congrArg (planarRibbon · _ _) hIoc)
        ext <;> simp [turnVec_apply]; ring
      · refine (image_planarRibbon _ (by fun_prop) (fun s => ?_) _).trans
          (congrArg (planarRibbon · _ _) hIco)
        ext <;> simp [turnVec_apply]; ring
    · rintro ⟨q, V, W, e, hq, rfl⟩
      obtain ⟨rfl, h'⟩ := Prod.mk.inj hq
      exact Prod.ext hsquare (arrow_mk_inv_eq (h'.trans hcoupon) e rfl
        (WeightModuleB.sigmaTensorIso k l j h) rfl)
    · rintro rfl
      exact ⟨_, _, _, WeightModuleB.sigmaTensorIso k l j h, Prod.ext rfl hcoupon.symm,
        Prod.ext hsquare.symm rfl⟩

end Pants

section Void

/-- **Reflections without ribbons**: let `W` be a bordism between decorated surfaces without marked
points and with zero classes, whose components all meet both ends.  The reflection of `W` with the
weight `n` is `W` with the opposite orientation and with the weight `-n`, and no other weight. -/
theorem isReflection_ofVoid_iff (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (hω : S.cohomologyClass = 0) (hω' : S'.cohomologyClass = 0) (W : BordismB S.surface S'.surface)
    (hW : ∀ x : W.carrier, ¬ Disjoint (connectedComponent x) (range W.inEnd))
    (hW' : ∀ x : W.carrier, ¬ Disjoint (connectedComponent x) (range W.outEnd)) (n m : ℤ) :
    IsReflection (CGP.DecoratedCobordism.ofVoid hS hS' hω hω' W hW n)
      (CGP.DecoratedCobordism.ofVoid hS' hS hω' hω W.reverse hW' m) ↔ m = -n := by
  have h0 : (CobordismGraph.void hS hS' W).figure = (∅, ∅) := CobordismGraph.figure_void hS hS' W
  refine ⟨fun ⟨_, _, _, _, _, h⟩ => h, fun h => ⟨fun w hw => ((congrArg Prod.snd h0).le hw).elim,
    Diffeomorph.refl _ _ _, ⟨fun x => Manifold.Orientation.preservesAt_id _ x,
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩, .of_eq ?_, ?_, h⟩⟩
  · refine (ManifoldFigure.map_id _).trans ((congrArg reversedFigure h0).trans ?_)
    refine Eq.trans ?_ (CobordismGraph.figure_void hS' hS W.reverse).symm
    exact Prod.ext (image_empty _) (eq_empty_iff_forall_notMem.2 fun w ⟨_, _, _, _, h, _⟩ => h)
  · exact ⟨⟨fun x => ⟨x.1, fun h => (CobordismGraph.support_void hS' hS W.reverse).le h⟩,
      continuous_subtype_val.subtype_mk _⟩, fun _ h => Or.symm h, fun _ => rfl, map_zero _⟩

end Void

section Examples

/-- **Real example, the unknot**: the 3-sphere with the round unknot, coloured by a typical module
`V_α` and with the weight `n`, has a reflection, and every reflection of it has the weight `-n`. -/
theorem exists_isReflection_unknot (α : ℂ) (hα : ∀ k : ℤ, α ≠ k) (d : Bool) (n : ℤ) :
    ∃ M : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r),
      M.graph.diagram.graph.ribbons = 1 ∧ (∃ M', IsReflection M M') ∧
        ∀ M', IsReflection M M' → M'.weight = -n := by
  obtain ⟨M, w, hM, hn, -⟩ := CGP.DecoratedCobordism.Sanity.exists_unknot_typical (r := r) α hα d n
  have h : M.graph.diagram.graph.ribbons = 1 ∧ M.graph.diagram.graph.coupons = 0 := by
    obtain ⟨W, T, c, hin, hout, hcomp, n, hadm⟩ := M
    simp only [CGP.DecoratedCobordism.Sanity.data] at hM
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj hM
    obtain ⟨rfl, -⟩ := Sigma.mk.inj (eq_of_heq h2)
    exact ⟨rfl, rfl⟩
  have hc : ∀ c, IsIso (M.graph.diagram.colouring.coupon c) := fun c => (Fin.cast h.2 c).elim0
  refine ⟨M, h.1, ⟨_, isReflection_turn M fun x _ => M.admissible x ?_⟩, ?_⟩
  · rw [range_eq_empty]
    exact disjoint_empty _
  · rintro M' ⟨-, -, -, -, -, hw⟩
    rw [hw, hn]

/-- **Non-example, the weight**: the reflection of a decorated cobordism with its old weight is not
a reflection when the weight is not zero. -/
theorem not_isReflection_of_weight_ne_zero {M : DecoratedCobordism S S'}
    {M' : DecoratedCobordism S' S} (hw : M.weight ≠ 0) :
    ¬ IsReflection M { M' with weight := M.weight } := by
  rintro ⟨-, -, -, -, -, h⟩
  exact hw (self_eq_neg.1 h)

end Examples

end Published5.DecoratedCobordism.Sanity
