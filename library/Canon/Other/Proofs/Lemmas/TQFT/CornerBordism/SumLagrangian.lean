import Canon.Other.Proofs.Lemmas.Algebra.MaslovRestrict
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.ClassTransport
import Canon.Other.Proofs.Lemmas.Manifold.LagrangianSum
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.InteriorPart
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.InteriorRelationComp

/-!
# Interior classes of disjoint unions of surfaces

An interior class of a disjoint union of surfaces is a pair of interior classes of the two, and
the form is the sum of their forms. So the classes restricting into two Lagrangians form a
Lagrangian, which splits over the components when the two do.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Bordism

variable {X Y X' Y' : ClosedOrientedManifold 1} (W : Bordism X Y) (V : Bordism X' Y')

/-- The inclusion of the first surface into a disjoint union. -/
def sumLeft : C(W.carrier, (W.sum V).carrier) :=
  ⟨Sum.inl, continuous_inl⟩

/-- The inclusion of the second surface into a disjoint union. -/
def sumRight : C(V.carrier, (W.sum V).carrier) :=
  ⟨Sum.inr, continuous_inr⟩

theorem map_sumLeft_mem (u : (W.sum V).interiorCohomology) :
    RealFirstCohomology.map (W.sumLeft V) u.1 ∈ W.interiorCohomology := by
  let g : C(X.carrier ⊕ Y.carrier, (X.disjointUnion X').carrier ⊕ (Y.disjointUnion Y').carrier) :=
    ⟨Sum.map Sum.inl Sum.inl, continuous_inl.sumMap continuous_inl⟩
  rw [mem_interiorCohomology, RealFirstCohomology.map_map,
    show (W.sumLeft V).comp W.boundaryInclusion = (W.sum V).boundaryInclusion.comp g from
      ContinuousMap.ext fun z ↦ by rcases z with x | y <;> rfl,
    ← RealFirstCohomology.map_map, mem_interiorCohomology.1 u.2, map_zero]

theorem map_sumRight_mem (u : (W.sum V).interiorCohomology) :
    RealFirstCohomology.map (W.sumRight V) u.1 ∈ V.interiorCohomology := by
  let g : C(X'.carrier ⊕ Y'.carrier, (X.disjointUnion X').carrier ⊕ (Y.disjointUnion Y').carrier) :=
    ⟨Sum.map Sum.inr Sum.inr, continuous_inr.sumMap continuous_inr⟩
  rw [mem_interiorCohomology, RealFirstCohomology.map_map,
    show (W.sumRight V).comp V.boundaryInclusion = (W.sum V).boundaryInclusion.comp g from
      ContinuousMap.ext fun z ↦ by rcases z with x | y <;> rfl,
    ← RealFirstCohomology.map_map, mem_interiorCohomology.1 u.2, map_zero]

/-- The restriction of interior classes to the first surface. -/
def sumFst : (W.sum V).interiorCohomology →ₗ[ℝ] W.interiorCohomology :=
  ((RealFirstCohomology.map (W.sumLeft V)).comp
    (W.sum V).interiorCohomology.subtype).codRestrict _ (W.map_sumLeft_mem V)

/-- The restriction of interior classes to the second surface. -/
def sumSnd : (W.sum V).interiorCohomology →ₗ[ℝ] V.interiorCohomology :=
  ((RealFirstCohomology.map (W.sumRight V)).comp
    (W.sum V).interiorCohomology.subtype).codRestrict _ (W.map_sumRight_mem V)

variable {W V}

theorem interior_sum_ext {u v : (W.sum V).interiorCohomology} (h₁ : W.sumFst V u = W.sumFst V v)
    (h₂ : W.sumSnd V u = W.sumSnd V v) : u = v :=
  Subtype.ext <| RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap
    (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)

/-- Interior classes of two surfaces make an interior class of their disjoint union. -/
theorem exists_sum_interior (p : W.interiorCohomology) (q : V.interiorCohomology) :
    ∃ w, W.sumFst V w = p ∧ W.sumSnd V w = q := by
  obtain ⟨w, el, er⟩ : ∃ w : RealFirstCohomology (W.sum V).carrier,
      RealFirstCohomology.map (W.sumLeft V) w = p.1 ∧
        RealFirstCohomology.map (W.sumRight V) w = q.1 :=
    exists_map_inlMap_eq_map_inrMap_eq p.1 q.1
  have hw : w ∈ (W.sum V).interiorCohomology := by
    rw [mem_interiorCohomology]
    refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_ <;> rw [map_zero] <;>
      refine RealFirstCohomology.eq_of_map_inlMap_of_map_inrMap ?_ ?_ <;>
      rw [map_zero, RealFirstCohomology.map_map, RealFirstCohomology.map_map]
    · rw [show (W.sum V).boundaryInclusion.comp (inlMap.comp inlMap) =
        (W.sumLeft V).comp (W.boundaryInclusion.comp inlMap) from rfl,
        ← RealFirstCohomology.map_map, el, ← RealFirstCohomology.map_map,
        mem_interiorCohomology.1 p.2, map_zero]
    · rw [show (W.sum V).boundaryInclusion.comp (inlMap.comp inrMap) =
        (W.sumRight V).comp (V.boundaryInclusion.comp inlMap) from rfl,
        ← RealFirstCohomology.map_map, er, ← RealFirstCohomology.map_map,
        mem_interiorCohomology.1 q.2, map_zero]
    · rw [show (W.sum V).boundaryInclusion.comp (inrMap.comp inlMap) =
        (W.sumLeft V).comp (W.boundaryInclusion.comp inrMap) from rfl,
        ← RealFirstCohomology.map_map, el, ← RealFirstCohomology.map_map,
        mem_interiorCohomology.1 p.2, map_zero]
    · rw [show (W.sum V).boundaryInclusion.comp (inrMap.comp inrMap) =
        (W.sumRight V).comp (V.boundaryInclusion.comp inrMap) from rfl,
        ← RealFirstCohomology.map_map, er, ← RealFirstCohomology.map_map,
        mem_interiorCohomology.1 q.2, map_zero]
  exact ⟨⟨w, hw⟩, Subtype.ext el, Subtype.ext er⟩

theorem sumLeft_mem_compl_away {x : W.carrier} (hx : x ∈ (W.away 1)ᶜ) :
    W.sumLeft V x ∈ ((W.sum V).away 1)ᶜ := by
  obtain ⟨⟨z, t⟩, ht, rfl⟩ := notMem_compl_iff.1 hx
  refine notMem_compl_iff.2 ⟨(Sum.map Sum.inl Sum.inl z, t), ht, ?_⟩
  rcases z with x | y <;> rfl

theorem sumRight_mem_compl_away {x : V.carrier} (hx : x ∈ (V.away 1)ᶜ) :
    W.sumRight V x ∈ ((W.sum V).away 1)ᶜ := by
  obtain ⟨⟨z, t⟩, ht, rfl⟩ := notMem_compl_iff.1 hx
  refine notMem_compl_iff.2 ⟨(Sum.map Sum.inr Sum.inr z, t), ht, ?_⟩
  rcases z with x | y <;> rfl

variable (W V)

/-- Chains representing the fundamental classes away from the collars add up to one for the
disjoint union. -/
theorem IsClassAway.sum {c : singularChains W.carrier 2} {c' : singularChains V.carrier 2}
    (hc : W.IsClassAway c) (hc' : V.IsClassAway c') :
    (W.sum V).IsClassAway (pushChain (W.sumLeft V) 2 c + pushChain (W.sumRight V) 2 c') := by
  have hE := finrank_collarModel 1
  refine ⟨?_, ?_⟩
  · rw [isCycleAway_succ, map_add, ← pushChain_singularBoundary, ← pushChain_singularBoundary]
    exact add_mem
      (pushChain_mem_chainsWithin _ (fun _ h ↦ sumLeft_mem_compl_away h) hc.boundary_mem)
      (pushChain_mem_chainsWithin _ (fun _ h ↦ sumRight_mem_compl_away h) hc'.boundary_mem)
  · rintro (x | x) hx
    · have hxW : x ∈ W.away 1 := by_contra fun h ↦ sumLeft_mem_compl_away h hx
      refine ((hc.2 x hxW).pushChain (f := W.sumLeft V) hE
        (W.isInteriorPoint_of_mem_away one_pos hxW)
        ((W.sum V).isInteriorPoint_of_mem_away one_pos hx)
        ((ContMDiff.inl (n := ∞)).mdifferentiable (by simp) _)
        (ManifoldOrientation.isOrientationPreserving_inl _ _ x)
        fun y hy ↦ Sum.inl_injective hy).congr (isNullAway_of_mem ?_)
      rw [add_sub_cancel_left]
      exact pushChain_mem _ (fun _ ↦ Sum.inr_ne_inl) c'
    · have hxV : x ∈ V.away 1 := by_contra fun h ↦ sumRight_mem_compl_away h hx
      refine ((hc'.2 x hxV).pushChain (f := W.sumRight V) hE
        (V.isInteriorPoint_of_mem_away one_pos hxV)
        ((W.sum V).isInteriorPoint_of_mem_away one_pos hx)
        ((ContMDiff.inr (n := ∞)).mdifferentiable (by simp) _)
        (ManifoldOrientation.isOrientationPreserving_inr _ _ x)
        fun y hy ↦ Sum.inr_injective hy).congr (isNullAway_of_mem ?_)
      rw [add_sub_cancel_right]
      exact pushChain_mem _ (fun _ ↦ Sum.inl_ne_inr) c

/-- The form of a disjoint union is the sum of the two forms. -/
theorem interiorCupForm_sum (u v : (W.sum V).interiorCohomology) :
    (W.sum V).interiorCupForm u v = W.interiorCupForm (W.sumFst V u) (W.sumFst V v) +
      V.interiorCupForm (W.sumSnd V u) (W.sumSnd V v) := by
  have hu := (W.sum V).isRepresentedBy_interiorCochain u
  have hv := (W.sum V).isRepresentedBy_interiorCochain v
  have nu := (W.sum V).isCollarNull_interiorCochain u
  rw [(W.sum V).interiorCupForm_eq_evalChain
      (IsClassAway.sum W V W.isClassAway_awayChain V.isClassAway_awayChain) hu hv nu, map_add,
    evalChain_cup_pushChain, evalChain_cup_pushChain]
  refine congrArg₂ (· + ·)
    (W.interiorCupForm_eq_evalChain W.isClassAway_awayChain (hu.map (W.sumLeft V))
      (hv.map (W.sumLeft V)) fun σ hσ ↦ nu _ ?_).symm
    (V.interiorCupForm_eq_evalChain V.isClassAway_awayChain (hu.map (W.sumRight V))
      (hv.map (W.sumRight V)) fun σ hσ ↦ nu _ ?_).symm
  · rintro _ ⟨t, rfl⟩
    exact sumLeft_mem_compl_away (hσ ⟨t, rfl⟩)
  · rintro _ ⟨t, rfl⟩
    exact sumRight_mem_compl_away (hσ ⟨t, rfl⟩)

/-- The interior classes of a disjoint union that restrict into given interior classes of the two
surfaces. -/
def summedClasses (L : Submodule ℝ W.interiorCohomology) (L' : Submodule ℝ V.interiorCohomology) :
    Submodule ℝ (W.sum V).interiorCohomology :=
  L.comap (W.sumFst V) ⊓ L'.comap (W.sumSnd V)

variable {W V} {L : Submodule ℝ W.interiorCohomology} {L' : Submodule ℝ V.interiorCohomology}

theorem mem_summedClasses {u : (W.sum V).interiorCohomology} :
    u ∈ W.summedClasses V L L' ↔ W.sumFst V u ∈ L ∧ W.sumSnd V u ∈ L' :=
  Iff.rfl

/-- The summed classes of two Lagrangians form a Lagrangian. -/
theorem isLagrangian_summedClasses
    (hL : IsLagrangian (V := W.interiorCohomology) W.interiorCupForm L)
    (hL' : IsLagrangian (V := V.interiorCohomology) V.interiorCupForm L') :
    IsLagrangian (V := (W.sum V).interiorCohomology) (W.sum V).interiorCupForm
      (W.summedClasses V L L') := by
  refine le_antisymm (fun v hv ↦ ?_) fun v hv u hu ↦ ?_
  · refine mem_summedClasses.2 ⟨hL.le ?_, hL'.le ?_⟩
    · intro p hp
      obtain ⟨w, h₁, h₂⟩ := exists_sum_interior p (0 : V.interiorCohomology)
      have := hv w (mem_summedClasses.2 ⟨by rwa [h₁], by rw [h₂]; exact L'.zero_mem⟩)
      show W.interiorCupForm p _ = 0
      simpa [interiorCupForm_sum, h₁, h₂] using this
    · intro q hq
      obtain ⟨w, h₁, h₂⟩ := exists_sum_interior (0 : W.interiorCohomology) q
      have := hv w (mem_summedClasses.2 ⟨by rw [h₁]; exact L.zero_mem, by rwa [h₂]⟩)
      show V.interiorCupForm q _ = 0
      simpa [interiorCupForm_sum, h₁, h₂] using this
  · show (W.sum V).interiorCupForm u v = 0
    rw [interiorCupForm_sum, hL.apply_eq_zero hu.1 hv.1, hL'.apply_eq_zero hu.2 hv.2, add_zero]

theorem sumFst_interiorPart {s : Set (W.sum V).carrier} (hs : IsClopen s)
    (u : (W.sum V).interiorCohomology) :
    W.sumFst V ((W.sum V).interiorPart hs u) =
      W.interiorPart (hs.preimage (W.sumLeft V).continuous) (W.sumFst V u) :=
  Subtype.ext (map_clopenPart hs _ _)

theorem sumSnd_interiorPart {s : Set (W.sum V).carrier} (hs : IsClopen s)
    (u : (W.sum V).interiorCohomology) :
    W.sumSnd V ((W.sum V).interiorPart hs u) =
      V.interiorPart (hs.preimage (W.sumRight V).continuous) (W.sumSnd V u) :=
  Subtype.ext (map_clopenPart hs _ _)

/-- The summed classes split over unions of components when the given ones do. -/
theorem summedClasses_le_split
    (hL : ∀ {t : Set W.carrier} (ht : IsClopen t), ∀ p ∈ L, W.interiorPart ht p ∈ L)
    (hL' : ∀ {t : Set V.carrier} (ht : IsClopen t), ∀ q ∈ L', V.interiorPart ht q ∈ L')
    {s : Set (W.sum V).carrier} (hs : IsClopen s) :
    W.summedClasses V L L' ≤ (W.summedClasses V L L' ⊓ (W.sum V).supportedClasses s) ⊔
      (W.summedClasses V L L' ⊓ (W.sum V).supportedClasses sᶜ) := by
  intro u hu
  have key : ∀ t (ht : IsClopen t), (W.sum V).interiorPart ht u ∈
      W.summedClasses V L L' ⊓ (W.sum V).supportedClasses t := fun t ht ↦
    ⟨⟨show W.sumFst V ((W.sum V).interiorPart ht u) ∈ L from
        (sumFst_interiorPart ht u).symm ▸ hL _ _ hu.1,
      show W.sumSnd V ((W.sum V).interiorPart ht u) ∈ L' from
        (sumSnd_interiorPart ht u).symm ▸ hL' _ _ hu.2⟩,
      by rw [supportedClasses_eq_range ht]; exact ⟨u, rfl⟩⟩
  refine Submodule.mem_sup.2 ⟨_, key s hs, _, key sᶜ hs.compl, ?_⟩
  rw [← partRest_interiorPart hs, partRest_apply, add_sub_cancel]

/-- The classes supported on a union of components restrict to those supported there. -/
theorem supportedClasses_sum {s : Set (W.sum V).carrier} (hs : IsClopen s) :
    (W.sum V).supportedClasses s = W.summedClasses V (W.supportedClasses (W.sumLeft V ⁻¹' s))
      (V.supportedClasses (W.sumRight V ⁻¹' s)) := by
  ext u
  rw [mem_summedClasses, supportedClasses_eq_range hs,
    supportedClasses_eq_range (hs.preimage (W.sumLeft V).continuous),
    supportedClasses_eq_range (hs.preimage (W.sumRight V).continuous),
    (isPart_interiorPart hs).mem_range, (isPart_interiorPart _).mem_range,
    (isPart_interiorPart _).mem_range, ← sumFst_interiorPart hs, ← sumSnd_interiorPart hs]
  exact ⟨fun h ↦ ⟨by rw [h], by rw [h]⟩, fun h ↦ interior_sum_ext h.1 h.2⟩

/-- On summed classes the index is the sum of the two indices. -/
theorem maslovIndex_summedClasses (A B C : Submodule ℝ W.interiorCohomology)
    (A' B' C' : Submodule ℝ V.interiorCohomology) :
    maslovIndex (V := (W.sum V).interiorCohomology) (W.sum V).interiorCupForm
        (W.summedClasses V A A') (W.summedClasses V B B') (W.summedClasses V C C') =
      maslovIndex (V := W.interiorCohomology) W.interiorCupForm A B C +
        maslovIndex (V := V.interiorCohomology) V.interiorCupForm A' B' C' := by
  let U : Submodule ℝ (W.sum V).interiorCohomology := ⊤
  have e : ∀ (D : Submodule ℝ W.interiorCohomology) (D' : Submodule ℝ V.interiorCohomology),
      (D.comap ((W.sumFst V).comp U.subtype) ⊓ D'.comap ((W.sumSnd V).comp U.subtype)).map
        U.subtype = W.summedClasses V D D' := fun D D' ↦
    Submodule.ext fun u ↦ ⟨fun ⟨_, hx, e⟩ ↦ e ▸ hx, fun hu ↦ ⟨⟨u, trivial⟩, hu, rfl⟩⟩
  rw [← e, ← e, ← e]
  refine maslovIndex_eq_add_of_lift (T := (W.sum V).interiorCohomology)
    (V := W.interiorCohomology) (W := V.interiorCohomology) _ _
    (fun x y ↦ interiorCupForm_sum W V x.1 y.1) ?_ ?_ <;>
  · intro p _ q _
    obtain ⟨w, h⟩ := exists_sum_interior p q
    exact ⟨⟨w, trivial⟩, h⟩

end Canon.Bordism

end
