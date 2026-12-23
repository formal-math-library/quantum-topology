import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.InfinityCat.ClassifyingEdgeValue
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.Links3.HigherCategory.NerveGrid
import Canon.Published3.HigherCategory.ClassificationDiagram

/-!
# Tests of the classification diagram

The simplices of the spaces are the grids whose vertical lines lie in the subset of weak
equivalences, and the space of objects is this subset. For the nerve of a category with a class of
arrows the result is the diagram of the nerves of the categories of functors, and for a
quasicategory with its equivalences it is the classifying diagram.
-/

noncomputable section

namespace Published3

namespace ClassificationDiagramSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

variable {S : SSet.{u}} (W : S.Subcomplex)

/-- Membership, vertex by vertex. -/
theorem mem_mapsWithVerticesIn {A : SSet.{u}} {W : S.Subcomplex} {m : SimplexCategoryᵒᵖ}
    {s : ((ihom A).obj S).obj m} :
    s ∈ (mapsWithVerticesIn A W).obj m ↔ ∀ a : A _⦋0⦌, (evalAt S a).app m s ∈ W.obj m := by
  simp [mapsWithVerticesIn]

/-- A grid `G` from `Δ[m] ⊗ Δ[n]` to `S` is an `n`-simplex of the space in degree `m` when its line
over every vertex of `Δ[m]` lies in `W`. -/
theorem exists_simplex_iff {m n : ℕ} (G : Δ[m] ⊗ Δ[n] ⟶ S) :
    (∃ t : ((classificationDiagram W).obj (op ⦋m⦌)) _⦋n⦌,
        t.1 = yonedaEquiv (MonoidalClosed.curry G)) ↔
      ∀ k : (Δ[m] : SSet.{u}) _⦋0⦌,
        yonedaEquiv (lift (const k) (𝟙 Δ[n]) ≫ G) ∈ W.obj (op ⦋n⦌) := by
  have h : ∀ k : (Δ[m] : SSet.{u}) _⦋0⦌,
      (evalAt S k).app _ (yonedaEquiv (MonoidalClosed.curry G)) =
        yonedaEquiv (lift (const k) (𝟙 Δ[n]) ≫ G) := fun k => by
    rw [← MonoidalClosed.uncurry_curry G, ← InfinityCat.comp_evalAt, MonoidalClosed.curry_uncurry,
      yonedaEquiv_comp]
  constructor
  · rintro ⟨t, ht⟩ k
    have := mem_mapsWithVerticesIn.1 t.2 k
    rw [ht] at this
    exact h k ▸ this
  · exact fun H => ⟨⟨_, mem_mapsWithVerticesIn.2 fun k => (h k).symm ▸ H k⟩, rfl⟩

/-- The space of objects is the simplicial set of the weak equivalences. -/
theorem nonempty_iso_obj_zero :
    Nonempty ((classificationDiagram W).obj (op ⦋0⦌) ≅ (W : SSet.{u})) := by
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  let f : ((mapsWithVerticesIn Δ[0] W : ((ihom Δ[0]).obj S).Subcomplex) : SSet.{u}) ⟶ W :=
    Subcomplex.homOfLE (iInf_le _ v) ≫ W.fromPreimage (evalAt S v)
  have : IsIso f := by
    refine (NatTrans.isIso_iff_isIso_app f).2 fun m => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · intro s t h
      exact Subtype.ext
        (InfinityCat.classifyingSegalSpace.evalAt_app_injective (congrArg Subtype.val h))
    · rintro ⟨w, hw⟩
      have h : (evalAt S v).app m (yonedaEquiv (n := m.unop)
          (MonoidalClosed.curry (snd Δ[0] _ ≫ yonedaEquiv.symm w))) = w := by
        rw [← yonedaEquiv_comp, InfinityCat.comp_evalAt, MonoidalClosed.uncurry_curry,
          lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
      refine ⟨⟨yonedaEquiv (n := m.unop) (MonoidalClosed.curry (snd Δ[0] _ ≫ yonedaEquiv.symm w)),
        mem_mapsWithVerticesIn.2 fun a => ?_⟩, Subtype.ext h⟩
      obtain rfl : a = v := stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      exact h.symm ▸ hw
  exact ⟨@asIso _ _ _ _ f this⟩

/-- For a quasicategory whose weak equivalences are its equivalences the classification diagram is
the classifying diagram. -/
theorem nonempty_iso_classifyingDiagram (C : SSet.{u}) [Quasicategory C] :
    Nonempty (classificationDiagram (InfinityCat.core C) ≅ InfinityCat.classifyingDiagram C) := by
  have h : ∀ A : SSet.{u}, mapsWithVerticesIn A (InfinityCat.core C) =
      InfinityCat.core ((ihom A).obj C) := fun A => by
    ext m s
    rw [mem_mapsWithVerticesIn]
    constructor
    · intro hs e
      refine (InfinityCat.isInvertibleEdge_iff_edge _).2
        (InfinityCat.isInvertibleEdge_of_components _ fun k => ?_)
      have h1 := (InfinityCat.isInvertibleEdge_iff_edge _).1 (hs k e)
      rw [Edge.mk'_edge] at h1 ⊢
      exact (NatTrans.naturality_apply (evalAt C k) e.op s).symm ▸ h1
    · intro hs a e
      refine InfinityCat.isInvertibleEdge_of_edge_eq ?_ ((hs e).map (evalAt C a))
      exact NatTrans.naturality_apply (evalAt C a) e.op s
  exact ⟨NatIso.ofComponents (fun m => Subcomplex.eqToIso (h _)) fun θ => rfl⟩

/-- For the nerve of a category and the nerve of the subcategory of the arrows in `P` this is the
diagram whose space in degree `m` is the nerve of the category of the functors from `[m]` and of the
natural transformations with components in `P`. -/
theorem nonempty_iso_nerveClassificationDiagram {C : Type u} [SmallCategory C]
    (P : MorphismProperty C) [P.IsMultiplicative] :
    Nonempty (classificationDiagram (Subcomplex.range (nerveMap (wideSubcategoryInclusion P))) ≅
      P.nerveClassificationDiagram) := by
  have h : ∀ m : SimplexCategoryᵒᵖ,
      Subcomplex.range (MonoidalClosed.curry (NerveGrid.evalChain P m)) =
        mapsWithVerticesIn (SSet.stdSimplex.obj m.unop)
          (Subcomplex.range (nerveMap (wideSubcategoryInclusion P))) := fun m => by
    ext l s
    exact (NerveGrid.mem_range_curry_evalChain P (m := m.unop.len) (l := l.unop.len)).trans
      mem_mapsWithVerticesIn.symm
  refine ⟨(NatIso.ofComponents (fun m => asIso (Subcomplex.toRange
    (MonoidalClosed.curry (NerveGrid.evalChain P m))) ≪≫ Subcomplex.eqToIso (h m))
    fun {m m'} θ => ?_).symm⟩
  exact (cancel_mono (Subcomplex.ι _)).1 (NerveGrid.map_comp_curry_evalChain P θ)

variable {W} {S' : SSet.{u}} {W' : S'.Subcomplex} (φ : S ⟶ S') (h : W ≤ W'.preimage φ)

/-- The map of classification diagrams takes a grid in `S` to its image in `S'`. -/
theorem classificationDiagramMap_app_val {m n : ℕ} (G : Δ[m] ⊗ Δ[n] ⟶ S)
    (t : ((classificationDiagram W).obj (op ⦋m⦌)) _⦋n⦌)
    (ht : t.1 = yonedaEquiv (MonoidalClosed.curry G)) :
    (((classificationDiagramMap φ h).app (op ⦋m⦌)).app (op ⦋n⦌) t).1 =
      yonedaEquiv (MonoidalClosed.curry (G ≫ φ)) := by
  change ((MonoidalClosed.pre (𝟙 Δ[m])).app S ≫ (ihom Δ[m]).map φ).app (op ⦋n⦌) t.1 = _
  rw [MonoidalClosed.pre_id, ht, MonoidalClosed.curry_natural_right, yonedaEquiv_comp]
  rfl

end ClassificationDiagramSanity

end Published3

end
