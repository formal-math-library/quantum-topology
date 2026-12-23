/-
Tests for the relative nerve functor and the last values of simplices.
-/
import Canon.Published3.InfinityCat.RelativeNerve
import Canon.Export.Higher.RelativeNerve.Sanity
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveCoCartesian
import Canon.Lemmas.Links3.InfinityCat.RelativeNerveEdge
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# Tests for `Published3.relativeNerveFunctor` and `Published3.relativeNerve.lastValue`

* The relative nerve functor is faithful; over a point it takes a diagram to its only value, and it
  sends the diagram of points to the nerve.
* By the last value the fibre of the relative nerve over `i` is `F i`, and an edge over `g : i ⟶ j`
  is a vertex `x` of `F i` with an edge of `F j` that starts at the image of `x`.
* For a diagram of quasicategories an edge is coCartesian exactly when its last value is an
  equivalence.  Example: the constant diagram at the 1-simplex has edges of both kinds over each
  morphism.
-/

namespace Published3
namespace RelativeNerveSanity

universe u

open CategoryTheory Simplicial Opposite

open Export (relativeNerve RelativeNerveSimplex)

variable {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}}

/-! ### The relative nerve functor -/

/-- Property: over the category with one object and one morphism the relative nerve functor is, up
to a natural isomorphism, the functor that takes a diagram to its only value. -/
theorem nonempty_const_comp_iso :
    Nonempty (Functor.const (Discrete PUnit.{u + 1}) ⋙ relativeNerveFunctor _ ⋙ Over.forget _ ≅
      𝟭 SSet.{u}) := by
  refine ⟨NatIso.ofComponents (fun K => NatIso.ofComponents (fun n => Equiv.toIso
    (Equiv.ofBijective _ (Export.RelativeNerveSanity.bijective_over_point
      ((Functor.const (Discrete PUnit.{u + 1})).obj K) n.unop))) ?_) ?_⟩
  · intro n m f
    ext s
    exact Export.RelativeNerveSanity.snd_map_of_constant K f.unop s
  · intro K L f
    rfl

/-- Value: the relative nerve of a diagram of points is the nerve. -/
theorem isIso_hom_of_unique [∀ (i : I) (k : SimplexCategoryᵒᵖ), Unique ((F.obj i).obj k)] :
    IsIso ((relativeNerveFunctor I).obj F).hom := by
  have (n : SimplexCategoryᵒᵖ) : IsIso (((relativeNerveFunctor I).obj F).hom.app n) :=
    (isIso_iff_bijective _).2 (Export.RelativeNerveSanity.bijective_proj_of_unique n)
  exact NatIso.isIso_of_isIso_app _

/-! ### Last values -/

/-- Property: by the last value the simplices over the constant chain at `i` are the simplices of
the value `F i`, so that the fibre of the relative nerve over `i` is `F i`. -/
theorem existsUnique_lastValue_eq (i : I) {n : SimplexCategory} (x : (F.obj i).obj (op n)) :
    ∃! s : RelativeNerveSimplex F n, s.chain = (Functor.const _).obj i ∧
      relativeNerve.lastValue s ≍ x := by
  obtain ⟨g, ⟨hg, hx⟩, hu⟩ := RelativeNerveSimplex.existsUnique_family_const i x
  refine ⟨⟨(Functor.const _).obj i, g, hg⟩, ⟨rfl, heq_of_eq hx⟩, ?_⟩
  rintro ⟨c, f, hf⟩ ⟨hc, hfx⟩
  change c = _ at hc
  subst hc
  obtain rfl : f = g := hu f ⟨hf, eq_of_heq hfx⟩
  rfl

/-- Property: the map of a natural transformation `α` applies `α` to the last values. -/
theorem lastValue_map (α : F ⟶ G) {n : SimplexCategory} (s : RelativeNerveSimplex F n) :
    relativeNerve.lastValue (show RelativeNerveSimplex G n from
      ((relativeNerveFunctor I).map α).left.app (op n) s) =
      (α.app _).app (op n) (relativeNerve.lastValue s) :=
  rfl

/-- Property: different natural transformations give different maps of relative nerves. -/
theorem faithful : (relativeNerveFunctor I).Faithful := by
  refine ⟨fun {F G α β} h => ?_⟩
  ext i n x
  obtain ⟨⟨c, f, hf⟩, ⟨hc, hx⟩, -⟩ := existsUnique_lastValue_eq (F := F) i (n := n.unop) x
  change c = _ at hc
  subst hc
  obtain rfl : f n.unop (𝟙 _) = x := eq_of_heq hx
  have h₁ := congr($(h).left.app n ⟨_, f, hf⟩)
  injection h₁ with h₂ h₃
  exact congr_fun (congr_fun h₃ n.unop) (𝟙 _)

/-- Property: an edge over `g : i ⟶ j` is given by a vertex `x` of `F i`, which is its source, and
an edge of `F j` that starts at the image of `x`, which is its last value. -/
theorem existsUnique_edge {i j : I} (g : i ⟶ j) (x : (F.obj i) _⦋0⦌) (e : (F.obj j) _⦋1⦌)
    (h : (F.obj j).δ 1 e = (F.map g).app _ x) :
    ∃! s : RelativeNerveSimplex F ⦋1⦌, s.chain = ComposableArrows.mk₁ g ∧
      relativeNerve.lastValue (show RelativeNerveSimplex F ⦋0⦌ from (relativeNerve F).δ 1 s) ≍ x ∧
      relativeNerve.lastValue s ≍ e :=
  ⟨RelativeNerveEdge.mk g x e h, ⟨rfl, heq_of_eq (RelativeNerveEdge.family_δ_one_mk g x e h),
    heq_of_eq (RelativeNerveEdge.family_id_mk g x e h)⟩,
    fun _ hs => RelativeNerveEdge.eq_mk h hs.1 hs.2.1 hs.2.2⟩

/-- Property: for a diagram of quasicategories an edge is coCartesian exactly when its last value is
an equivalence. -/
theorem isCoCartesianEdge_iff (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (s : RelativeNerveSimplex F ⦋1⦌) :
    InfinityCat.IsCoCartesianEdge (relativeNerve.proj F) s ↔
      (F.obj _).IsInvertibleEdge (relativeNerve.lastValue s) := by
  have h : InfinityCat.Monadicity.lastValue s rfl = relativeNerve.lastValue s :=
    InfinityCat.Monadicity.lastValue_rfl s
  rw [← h]
  exact ⟨fun he => InfinityCat.Monadicity.isInvertibleEdge_lastValue hF he rfl,
    InfinityCat.Monadicity.isCoCartesianEdge_proj hF s⟩

/-- Example: over each morphism the relative nerve of the constant diagram at the 1-simplex has an
edge that is coCartesian and one that is not. -/
theorem exists_isCoCartesianEdge_and_not {i j : I} (g : i ⟶ j) :
    ∃ s t : RelativeNerveSimplex ((Functor.const I).obj (Δ[1] : SSet.{u})) ⦋1⦌,
      s.chain = ComposableArrows.mk₁ g ∧ t.chain = ComposableArrows.mk₁ g ∧
      InfinityCat.IsCoCartesianEdge (relativeNerve.proj _) s ∧
      ¬ InfinityCat.IsCoCartesianEdge (relativeNerve.proj _) t := by
  let F : I ⥤ SSet.{u} := (Functor.const I).obj Δ[1]
  have hF (i : I) : SSet.Quasicategory (F.obj i) := SSet.ChainColimit.quasicategory_stdSimplex 1
  let e : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let x : (Δ[1] : SSet.{u}) _⦋0⦌ := Δ[1].δ 1 e
  have key (x : (Δ[1] : SSet.{u}) _⦋0⦌) (y : (Δ[1] : SSet.{u}) _⦋1⦌) (h : Δ[1].δ 1 y = x) :
      InfinityCat.IsCoCartesianEdge (relativeNerve.proj F) (RelativeNerveEdge.mk (F := F) g x y h) ↔
        Δ[1].IsInvertibleEdge y :=
    (isCoCartesianEdge_iff hF _).trans
      (iff_of_eq (congrArg Δ[1].IsInvertibleEdge (Δ[1].map_id_apply (op ⦋1⦌) y)))
  refine ⟨RelativeNerveEdge.mk (F := F) g x (Δ[1].σ 0 x) (SSet.δ_comp_σ_succ_apply 0 x),
    RelativeNerveEdge.mk (F := F) g x e rfl, rfl, rfl,
    (key _ _ _).2 ⟨(SSet.Edge.InvStruct.invStructId x).ofEq rfl⟩, fun h => ?_⟩
  obtain ⟨h₂⟩ := (key _ _ _).1 h
  let f : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv h₂.inv.edge
  have h₃ : f.toOrderHom 0 = 1 :=
    congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ => (SSet.stdSimplex.objEquiv z).toOrderHom 0)
      h₂.inv.src_eq
  have h₄ : f.toOrderHom 1 = 0 :=
    congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ => (SSet.stdSimplex.objEquiv z).toOrderHom 0)
      h₂.inv.tgt_eq
  have h₅ := f.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [h₃, h₄] at h₅
  exact absurd h₅ (by decide)

end RelativeNerveSanity
end Published3
