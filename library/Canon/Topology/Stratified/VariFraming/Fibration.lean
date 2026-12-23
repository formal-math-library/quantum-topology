import Canon.Topology.Stratified.VariFraming.DwyerKan
import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan.Fibration
import Canon.Topology.Homotopy.LiftingFunction

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory HomotopicalAlgebra

namespace VectInj.Framed

/-- The functor `π₀` of the endpoint functor sends the class of a morphism `γ` of the model to the
class of its end point, a linear injection.
See more: Groth, A short course on ∞-categories, Perspective 1.33, unnumbered, pdf p. 17.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem homotopyCategoryMap_endpoint_map_cls {a b : Framed} (γ : HomSpace a b) :
    (EnrichedFunctor.transport TopCat.toSSet endpointTop).homotopyCategoryMap.map (cls γ) =
      SSet.π₀.mk (X := TopCat.toSSet.obj (TopCat.of (Inj a.dim b.dim)))
        (vertex (T := TopCat.of (Inj a.dim b.dim)) (endpoint γ)) := rfl

/-- Every vertex of the singular complex of a space is the vertex at a point: the value of the
vertex (a map from the one-point simplex) at the only point.
No printed source: the library's model, see the module docstring.

Catalogue: qt-def-vari-framing. -/
theorem vertex_toSSetObjEquiv {T : TopCat.{0}} (v : (TopCat.toSSet.obj T) _⦋0⦌) :
    vertex (TopCat.toSSetObjEquiv T (op ⦋0⦌) v default) = v := by
  apply (TopCat.toSSetObjEquiv T (op ⦋0⦌)).injective
  ext z
  simp only [vertex, Equiv.apply_symm_apply, ContinuousMap.const_apply]
  rw [Subsingleton.elim z default]

/-- The frame of the lift of a linear injection `f : ℝᵐ ↪ ℝⁿ` (`n ≤ m`, so `n = m`) at the object
`a = (m, g)` of the model: the automorphism `h = f ∘ g ∘ ι` of `ℝⁿ`, `ι : ℝⁿ → ℝᵐ` the standard
inclusion. An injective endomorphism of `ℝⁿ` is an automorphism.
No printed source: the library's model, see the module docstring.

Catalogue: qt-def-vari-framing. -/
noncomputable def liftFrame (a : Framed) (n : ℕ) (hn : n ≤ a.dim)
    (f : EuclideanSpace ℝ (Fin a.dim) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hf : Function.Injective f) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  have hp : Function.Injective (pad n a.dim) := by
    rw [pad_eq_inclusion hn]
    exact (NatPoset.inclusion hn).2
  (LinearEquiv.ofInjectiveEndo ((f.comp ((a.frame : EuclideanSpace ℝ (Fin a.dim) →L[ℝ]
      EuclideanSpace ℝ (Fin a.dim)).comp (pad n a.dim))).toLinearMap)
    (hf.comp (a.frame.injective.comp hp))).toContinuousLinearEquiv

/-- `liftFrame` is `f ∘ g ∘ ι` pointwise.
No printed source: the library's model, see the module docstring.

Catalogue: qt-def-vari-framing. -/
theorem liftFrame_apply (a : Framed) (n : ℕ) (hn : n ≤ a.dim)
    (f : EuclideanSpace ℝ (Fin a.dim) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hf : Function.Injective f) (v : EuclideanSpace ℝ (Fin n)) :
    liftFrame a n hn f hf v = f (a.frame (pad n a.dim v)) := rfl

/-- The base point of the hom-space from `a` to the object `(n, liftFrame a n f)` is `f`: the
straight morphism there ends at `f`.
No printed source: the library's model, see the module docstring.

Catalogue: qt-def-vari-framing. -/
theorem base_liftFrame (a : Framed) (n : ℕ) (hn : n ≤ a.dim) (hn' : a.dim ≤ n)
    (f : EuclideanSpace ℝ (Fin a.dim) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hf : Function.Injective f) :
    base a ⟨n, liftFrame a n hn f hf⟩ = f := by
  refine ContinuousLinearMap.ext fun v => ?_
  have := congrArg (fun F => f (a.frame (F (a.frame.symm v)))) (pad_comp_pad a.dim hn')
  simp only [ContinuousLinearMap.comp_apply, pad_self, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.apply_symm_apply] at this
  exact this

/-- The endpoint functor of the Moore-path model is an isofibration on homotopy categories `π₀`:
an isomorphism `ℝᵐ ≅ ℝⁿ` of `π₀ Vectinj` out of the image of `a = (m, g)` lifts to the class of the
straight morphism `a → (n, f ∘ g ∘ ι)`, an isomorphism lying over it on the nose. This is clause
(i) of `EnrichedFunctor.IsDwyerKanFibration` for the endpoint functor.
See more: Groth, A short course on ∞-categories, Perspective 1.33, unnumbered, pdf p. 17.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem isIsofibration_homotopyCategoryMap_endpoint :
    (EnrichedFunctor.transport TopCat.toSSet endpointTop).homotopyCategoryMap.IsIsofibration := by
  intro a b e
  obtain ⟨x, hx⟩ := SSet.π₀.mk_surjective
    (X := TopCat.toSSet.obj (TopCat.of (Inj a.dim (VectInj.dim b)))) e.hom
  obtain ⟨y, -⟩ := SSet.π₀.mk_surjective
    (X := TopCat.toSSet.obj (TopCat.of (Inj (VectInj.dim b) a.dim))) e.inv
  let f := TopCat.toSSetObjEquiv _ (op ⦋0⦌) x default
  let g := TopCat.toSSetObjEquiv _ (op ⦋0⦌) y default
  have h₁ : a.dim ≤ VectInj.dim b := dim_le_of_injective f.2
  have h₂ : VectInj.dim b ≤ a.dim := dim_le_of_injective g.2
  let a' : Framed := ⟨VectInj.dim b, liftFrame a _ h₂ f.1 f.2⟩
  have h : a.dim = a'.dim := le_antisymm h₁ h₂
  refine ⟨a', ⟨cls (straight a a' h.le), cls (straight a' a h.ge), ?_, ?_⟩, rfl, ?_⟩
  · exact (cls_comp _ _).trans ((congrArg cls (compFun_straight_straight h)).trans
      (cls_id _).symm)
  · exact (cls_comp _ _).trans ((congrArg cls (compFun_straight_straight h.symm)).trans
      (cls_id _).symm)
  · refine (Category.comp_id _).trans
      ((homotopyCategoryMap_endpoint_map_cls _).trans (Eq.trans ?_ hx))
    rw [← vertex_toSSetObjEquiv x]
    congr 2
    exact Subtype.ext (base_liftFrame a _ h₂ h₁ f.1 f.2)

/-- The endpoint functor of the model of `[n]` sends the class of a morphism to the class of its
end point.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.24 and display (2), pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem homotopyCategoryMap_endpointAtMost_map_clsAtMost {n : ℕ} (a b : AtMost n)
    (γ : HomSpace a.1 b.1) :
    (EnrichedFunctor.transport TopCat.toSSet (endpointAtMostTop n)).homotopyCategoryMap.map
        (clsAtMost a b γ) =
      SSet.π₀.mk (X := TopCat.toSSet.obj (TopCat.of (Inj a.1.dim b.1.dim)))
        (vertex (T := TopCat.of (Inj a.1.dim b.1.dim)) (endpoint γ)) := rfl

/-- The endpoint functor of the model of `[n] → ℤ≥0 → Vectinj` is an isofibration on `π₀`: the
lift of `e : ℝᵐ ≅ ℝᵐ'` at `(m, g)` is the straight morphism to `(m', f ∘ g ∘ ι)`, an object of the
model of `[n]` since `m' = m ≤ n`. Clause (i) of the fibration, in the `[n]` form.
See more: Groth, A short course on ∞-categories, Perspective 1.33, unnumbered, pdf p. 17.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.24 and display (2), pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem isIsofibration_homotopyCategoryMap_endpointAtMost (n : ℕ) :
    (EnrichedFunctor.transport TopCat.toSSet (endpointAtMostTop n)).homotopyCategoryMap
      |>.IsIsofibration := by
  intro a b e
  let a₀ : AtMost n := a
  obtain ⟨x, hx⟩ := SSet.π₀.mk_surjective
    (X := TopCat.toSSet.obj (TopCat.of (Inj a₀.1.dim (VectInj.dim b)))) e.hom
  obtain ⟨y, -⟩ := SSet.π₀.mk_surjective
    (X := TopCat.toSSet.obj (TopCat.of (Inj (VectInj.dim b) a₀.1.dim))) e.inv
  let f := TopCat.toSSetObjEquiv _ (op ⦋0⦌) x default
  let g := TopCat.toSSetObjEquiv _ (op ⦋0⦌) y default
  have h₁ : a₀.1.dim ≤ VectInj.dim b := dim_le_of_injective f.2
  have h₂ : VectInj.dim b ≤ a₀.1.dim := dim_le_of_injective g.2
  let a' : AtMost n := ⟨⟨VectInj.dim b, liftFrame a₀.1 _ h₂ f.1 f.2⟩, h₂.trans a₀.2⟩
  have h : a₀.1.dim = a'.1.dim := le_antisymm h₁ h₂
  refine ⟨a', ⟨clsAtMost a₀ a' (straight a₀.1 a'.1 h.le),
    clsAtMost a' a₀ (straight a'.1 a₀.1 h.ge), ?_, ?_⟩, rfl, ?_⟩
  · exact (clsAtMost_comp _ _ _ _ _).trans
      ((congrArg _ (compFun_straight_straight h)).trans (clsAtMost_id _).symm)
  · exact (clsAtMost_comp _ _ _ _ _).trans
      ((congrArg _ (compFun_straight_straight h.symm)).trans (clsAtMost_id _).symm)
  · refine (Category.comp_id _).trans
      ((homotopyCategoryMap_endpointAtMost_map_clsAtMost _ _ _).trans (Eq.trans ?_ hx))
    rw [← vertex_toSSetObjEquiv x]
    congr 2
    exact Subtype.ext (base_liftFrame a₀.1 _ h₂ h₁ f.1 f.2)

/-- The endpoint functor of the model is a fibration of simplicial categories exactly when each of
its maps of mapping spaces is a Kan fibration: clause (i) holds
(`isIsofibration_homotopyCategoryMap_endpoint`), so clause (ii) is what is left.
See more: Groth, A short course on ∞-categories, Perspective 1.33, unnumbered, pdf p. 17.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem isDwyerKanFibration_endpoint_iff :
    (EnrichedFunctor.transport TopCat.toSSet endpointTop).IsDwyerKanFibration ↔
      ∀ a b : Simplicial, SSet.modelCategoryQuillen.J.rlp
        ((EnrichedFunctor.transport TopCat.toSSet endpointTop).map a b) := by
  open SSet.modelCategoryQuillen in
  exact ⟨fun h a b => (fibration_iff _).1 (h.fibration a b),
    fun h => ⟨isIsofibration_homotopyCategoryMap_endpoint,
      fun a b => (fibration_iff _).2 (h a b)⟩⟩

/-- The endpoint functor of the model of `[n]` is a fibration of simplicial categories exactly when
each of its maps of mapping spaces is a Kan fibration: clause (i) holds
(`isIsofibration_homotopyCategoryMap_endpointAtMost`).
See more: Groth, A short course on ∞-categories, Perspective 1.33, unnumbered, pdf p. 17.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.24 and display (2), pdf p. 14.

Catalogue: qt-def-vari-framing. -/
theorem isDwyerKanFibration_endpointAtMost_iff (n : ℕ) :
    (EnrichedFunctor.transport TopCat.toSSet (endpointAtMostTop n)).IsDwyerKanFibration ↔
      ∀ a b : TransportEnrichment TopCat.toSSet.{0} (AtMost n), SSet.modelCategoryQuillen.J.rlp
        ((EnrichedFunctor.transport TopCat.toSSet (endpointAtMostTop n)).map a b) := by
  open SSet.modelCategoryQuillen in
  exact ⟨fun h a b => (fibration_iff _).1 (h.fibration a b),
    fun h => ⟨isIsofibration_homotopyCategoryMap_endpointAtMost n,
      fun a b => (fibration_iff _).2 (h a b)⟩⟩

section Lifting

open TopologicalSpace unitInterval
open scoped NNReal

/-- The Moore path of length `s ∈ [0, 1]` that runs along a path `f : [0, 1] → E` up to time `s`
and then stays at `f s`: `t ↦ f (min t s)`.
No printed source for this construction;

Catalogue: qt-def-vari-framing. -/
noncomputable def segment {E : Type*} [TopologicalSpace E] (f : C(I, E)) (s : I) : MoorePath E :=
  ⟨(⟨s.1, s.2.1⟩, ⟨fun t => f ⟨min t.1 s.1, le_min t.2 s.2.1, (min_le_right _ _).trans s.2.2⟩,
    f.continuous.comp ((continuous_subtype_val.min continuous_const).subtype_mk _)⟩),
    fun t ht => by
      change f _ = f _
      congr 1
      apply Subtype.ext
      change min t.1 s.1 = min s.1 s.1
      rw [min_self, min_eq_right (show s.1 ≤ t.1 from ht)]⟩

/-- The segment of `f` up to `s` starts at `f 0`.
See more: May, The geometry of iterated loop spaces, §12, unnumbered, prose before Definition 12.5.

Catalogue: qt-def-vari-framing. -/
theorem segment_zero_apply {E : Type*} [TopologicalSpace E] (f : C(I, E)) (s : I) :
    (segment f s).1.2 0 = f 0 := by
  change f _ = f _
  congr 1
  exact Subtype.ext (min_eq_left s.2.1)

/-- The segment of `f` up to `s` ends at `f s`.
See more: May, The geometry of iterated loop spaces, §12, unnumbered, prose before Definition 12.5.

Catalogue: qt-def-vari-framing. -/
theorem segment_end {E : Type*} [TopologicalSpace E] (f : C(I, E)) (s : I) :
    (segment f s).1.2 (segment f s).1.1 = f s := by
  change f _ = f _
  congr 1
  exact Subtype.ext (min_self _)

/-- The segment is continuous in the path and the time.
See more: May, The geometry of iterated loop spaces, §12, unnumbered, prose before Definition 12.5.

Catalogue: qt-def-vari-framing. -/
theorem continuous_segment {E : Type*} [TopologicalSpace E] :
    Continuous fun q : C(I, E) × I => segment q.1 q.2 := by
  let G : C((C(I, E) × I) × ℝ≥0, E) :=
    ⟨fun q => q.1.1 ⟨min q.2.1 q.1.2.1, le_min q.2.2 q.1.2.2.1,
      (min_le_right _ _).trans q.1.2.2.2⟩,
      continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
        (((continuous_subtype_val.comp continuous_snd).min
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).subtype_mk _))⟩
  exact ((((continuous_subtype_val.comp continuous_snd).subtype_mk _)).prodMk
    G.curry.continuous).subtype_mk _

/-- The end-point evaluation `HomSpace a b → Inj m n` of the model, as a continuous map.
No printed source: the library's model, see the module docstring.

Catalogue: qt-def-vari-framing. -/
noncomputable def endpointMap (a b : Framed) : C(HomSpace a b, Inj a.dim b.dim) :=
  ⟨endpoint, continuous_endpoint a b⟩

/-- The lift, at time `s`, of a path `f` of injections starting at the end point of a morphism
`γ : a → b` of the model: `γ` followed by the segment of `f` up to `s`. It starts at the base
point, so it is again a morphism `a → b`.
No printed source for this construction;

Catalogue: qt-def-vari-framing. -/
noncomputable def extend {a b : Framed}
    (ef : {ef : HomSpace a b × C(I, Inj a.dim b.dim) // endpointMap a b ef.1 = ef.2 0}) (s : I) :
    HomSpace a b :=
  ⟨ef.1.1.1.trans (segment ef.1.2 s) (ef.2.trans (segment_zero_apply _ _).symm),
    (congrArg Subtype.val (trans_start _ _ _)).trans ef.1.1.2⟩

/-- The lift at time `s` ends at `f s`.
See more: May, The geometry of iterated loop spaces, §12, unnumbered, prose before Definition 12.5.

Catalogue: qt-def-vari-framing. -/
theorem endpoint_extend {a b : Framed}
    (ef : {ef : HomSpace a b × C(I, Inj a.dim b.dim) // endpointMap a b ef.1 = ef.2 0}) (s : I) :
    endpoint (extend ef s) = ef.1.2 s := by
  exact (trans_end _ _ (ef.2.trans (segment_zero_apply _ _).symm)).trans (segment_end _ _)

/-- The length of the lift at time `s` is the length of `γ` plus `s`.
See more: May, The geometry of iterated loop spaces, §12, unnumbered, prose before Definition 12.5.

Catalogue: qt-def-vari-framing. -/
theorem extend_length {a b : Framed}
    (ef : {ef : HomSpace a b × C(I, Inj a.dim b.dim) // endpointMap a b ef.1 = ef.2 0}) (s : I) :
    ((extend ef s).1.1.1 : ℝ) = (ef.1.1.1.1.1 : ℝ) + s :=
  NNReal.coe_add _ _

/-- The lift is continuous in the lifting datum and the time.
See more: May, The geometry of iterated loop spaces, §12, unnumbered, prose before Definition 12.5.

Catalogue: qt-def-vari-framing. -/
theorem continuous_extend (a b : Framed) :
    Continuous fun q : {ef : HomSpace a b × C(I, Inj a.dim b.dim) //
      endpointMap a b ef.1 = ef.2 0} × I => extend q.1 q.2 := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_trans
    (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))
    (continuous_segment.comp ((continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))
    _

/-- The end-point evaluation of based Moore paths has a lifting function: a morphism `γ : a → b`
of the model and a path `f` of injections from its end point lift to the path `s ↦ γ · f|[0, s]`
of morphisms, which starts at `γ` and ends over `f`. (A remark, not part of the statement: a map
with a lifting function is a Hurewicz fibration.) This is the topological half of clause (ii) of
the fibration for the endpoint functor.
No printed source for this construction;

Catalogue: qt-def-vari-framing. -/
noncomputable def endpointLiftingFunction (a b : Framed) :
    ContinuousMap.LiftingFunction (endpointMap a b) where
  lift := ContinuousMap.curry ⟨fun q => extend q.1 q.2, continuous_extend a b⟩
  lift_zero ef := by
    refine Subtype.ext (Subtype.ext (Prod.ext (add_zero _) (ContinuousMap.ext fun t => ?_)))
    change (if t ≤ ef.1.1.1.1.1 then ef.1.1.1.1.2 t else (segment ef.1.2 0).1.2 _) = _
    split_ifs with ht
    · rfl
    · have h0 : (segment ef.1.2 0).1.2 (t - ef.1.1.1.1.1) = ef.1.2 0 := by
        change ef.1.2 _ = ef.1.2 _
        congr 1
        exact Subtype.ext (min_eq_right (NNReal.coe_nonneg _))
      rw [h0, ← ef.2]
      exact (ef.1.1.1.2 t (le_of_not_ge ht)).symm
  comp_lift ef := by
    ext1 s
    exact endpoint_extend ef s

end Lifting

end VectInj.Framed
