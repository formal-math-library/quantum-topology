/-
Tests for matching objects and matching maps.
-/
import Canon.AlgebraicTopology.Reedy.Latching.Sanity
import Canon.Lemmas.Links2.Reedy.MatchingIso
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tests for matching objects and matching maps

* The components of the matching map are the structure maps, and at an object of least degree the
  matching object is terminal.
* For an `N`-uple simplicial space the points of the matching object are the maps out of the
  boundary of the representable; the matching map restricts a point of a level, read as a map out of
  the representable.
* For a simplicial space the matching map is the one that the boundary of the simplex gives.
* The boundary of a square is determined by the four edges.
* The boundary of the representable itself is not filled: there the matching map is not surjective.
-/

namespace Published2.ReedyMatchingSanity

universe u

open CategoryTheory Opposite Limits Simplicial HigherCat HomotopicalAlgebra Reedy

section General

variable {C : Type*} [Category C] {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative]
  [W₂.IsMultiplicative] {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
  (r : ReedyStructure W₁ W₂ α) {D : Type*} [Category D] (X : C ⥤ D) (i : C)
  [HasLimit (r.matchingForget i ⋙ X)]

/-- **The matching map is given by the structure maps.** -/
theorem matchingMap_π (f : r.MatchingCategory i) :
    matchingMap r X i ≫ limit.π (r.matchingForget i ⋙ X) f = X.map f.obj.hom.hom :=
  limit.lift_π _ f

/-- At an object of least degree there is nothing to match: the matching object is terminal. -/
theorem nonempty_isTerminal (h : r.deg i = ⊥) : Nonempty (IsTerminal (matchingObject r X i)) :=
  r.nonempty_isTerminal_matchingObject i X h

end General

variable {N : ℕ} (X : NUpleSimplicialSpace.{u} N) (a : Fin N → SimplexCategory)

/-- The values of a point of the space of maps from the boundary are compatible. -/
def cone : WeightedCone (representableBoundaryPresheaf.{u} a).toFunctor X :=
  .mk (boundaryMaps X a) (fun _ f => boundaryValue X a f) fun m m' f g => by
    ext l φ
    exact (NatTrans.naturality_apply φ g f).symm

/-- Compatible families of maps to the levels give a map to the space of maps from the boundary. -/
def lift (s : WeightedCone (representableBoundaryPresheaf.{u} a).toFunctor X) :
    s.pt ⟶ boundaryMaps X a where
  app l := TypeCat.ofHom fun x =>
    { app := fun m => TypeCat.ofHom fun f => (WeightedCone.π s f).app l x
      naturality := fun m m' g => by
        ext f
        exact (congrArg (fun k => k.app l x) (WeightedCone.w s f g)).symm }
  naturality l l' g := by
    ext x
    refine NatTrans.ext (funext fun m => ?_)
    ext f
    exact NatTrans.naturality_apply (WeightedCone.π s f) g x

/-- The space of maps from the boundary is the limit of the simplicial space weighted by the
boundary. -/
theorem nonempty_isLimit : Nonempty (cone X a).IsLimit := by
  refine ⟨⟨lift X a, fun s f => rfl, fun s h hh => ?_⟩⟩
  ext l x
  refine NatTrans.ext (funext fun m => ?_)
  ext f
  exact congrArg (fun k => k.app l x) (hh (Functor.elementsMk _ m f))

/-- **Restriction to the boundary.** For an `N`-uple simplicial space the points of the matching
object are the maps from the boundary of the representable.  A point `c` of the level `X_a` is a map
from the representable to `X`, and the matching map restricts it to the boundary. -/
theorem exists_iso_boundaryMaps :
    ∃ e : matchingObject (multiSimplices N).op X (op a) ≅ boundaryMaps X a,
      ∀ (c : (X.obj (op a)) _⦋0⦌) (m : (Fin N → SimplexCategory)ᵒᵖ)
        (f : (representableBoundaryPresheaf.{u} a).toFunctor.obj m),
        ((matchingMap (multiSimplices N).op X (op a) ≫ e.hom).app _ c).app m f =
          ((representableBoundaryι a ≫ representable.desc c).app m).app (op ⦋0⦌) f := by
  refine ⟨matchingIso X a, fun c m f => ?_⟩
  have h : (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  rw [matchingMap_matchingIso]
  change _ = (X.obj m).map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op _
  rw [h, op_id, (X.obj m).map_id]
  rfl

/-- For `N = 1` the restriction to the boundary is the matching map of a simplicial space `Y`, with
values in the limit of `Y` weighted by the boundary `∂Δ[n]`. -/
private theorem exists_iso_boundaryMaps_simplicial (Y : SimplicialObject SSet.{u}) (n : ℕ)
    [HasWeightedLimit (∂Δ[n] : SSet.{0}) Y] :
    let X : NUpleSimplicialSpace.{u} 1 := (Pi.eval (fun _ => SimplexCategory) 0).op ⋙ Y
    ∃ e : SimplicialObject.matchingObject n Y ≅ boundaryMaps X fun _ => ⦋n⦌,
      SimplicialObject.matchingMap n Y ≫ e.hom = restrictToBoundary X fun _ => ⦋n⦌ := by
  intro X
  let a : Fin 1 → SimplexCategory := fun _ => ⦋n⦌
  let W := (representableBoundaryPresheaf.{u} a).toFunctor
  let F : ∀ {m}, W.obj m → (∂Δ[n] : SSet.{0}).obj (op (m.unop 0)) := fun {m} f =>
    ⟨SSet.stdSimplex.objEquiv.symm (f.1.down 0), by
      obtain ⟨i, hi⟩ := (mem_representableBoundaryPresheaf_iff f.1).1 f.2
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hi⟩
  let G : ∀ {j}, (∂Δ[n] : SSet.{0}).obj j → W.obj (op fun _ => j.unop) := fun {j} s =>
    ⟨⟨fun _ => SSet.stdSimplex.objEquiv s.1⟩, (mem_representableBoundaryPresheaf_iff _).2 ⟨0, s.2⟩⟩
  let hom : SimplicialObject.matchingObject n Y ⟶ boundaryMaps X a := lift X a
    (.mk _ (fun m f => Functor.weightedLimObjObjπ (∂Δ[n] : SSet.{0}) Y (F f)) fun m m' f g =>
      Functor.weightedLimObjObj_w _ _ (F f) (g.unop 0).op)
  let inv : boundaryMaps X a ⟶ SimplicialObject.matchingObject n Y :=
    (Functor.isLimitWeightedLimCone (∂Δ[n] : SSet.{0}) Y).lift (fun j s => boundaryValue X a (G s))
      fun j j' s g => (cone X a).w (G s) (Quiver.Hom.op fun _ => g.unop)
  have hinv : ∀ {j} (s : (∂Δ[n] : SSet.{0}).obj j),
      inv ≫ Functor.weightedLimObjObjπ (∂Δ[n] : SSet.{0}) Y s = boundaryValue X a (G s) := fun s =>
    Functor.isLimitWeightedLimCone_fac _ _ _ _ s
  refine ⟨⟨hom, inv, ?_, ?_⟩, ?_⟩
  · refine Functor.weightedLimObjObj.hom_ext fun s => ?_
    rw [Category.assoc, hinv, Category.id_comp]
    rfl
  · refine WeightedCone.IsLimit.hom_ext (nonempty_isLimit X a).some fun {m} f => ?_
    let g : (op fun _ => m.unop 0 : (Fin 1 → SimplexCategory)ᵒᵖ) ⟶ m :=
      Quiver.Hom.op fun i => eqToHom (congrArg m.unop (Subsingleton.elim i 0))
    have hg : W.map g (G (F f)) = f := by
      refine Subtype.ext (ULift.ext _ _ (funext fun i => ?_))
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact Category.id_comp (f.1.down 0)
    have h1 : X.map g = 𝟙 _ := Y.map_id _
    have h2 := (cone X a).w (G (F f)) g
    rw [hg, h1] at h2
    exact (Category.assoc _ _ _).trans ((hinv (F f)).trans
      ((Category.comp_id (boundaryValue X a (G (F f)))).symm.trans
        (h2.trans (Category.id_comp _).symm)))
  · refine WeightedCone.IsLimit.hom_ext (nonempty_isLimit X a).some fun {m} f => ?_
    exact (Category.assoc _ _ _).trans (Functor.isLimitWeightedLimCone_fac _ _ _ _ (F f))

/-- **Simplicial spaces.** For a simplicial space `Y` the matching map is the one with values in the
limit of `Y` weighted by the boundary `∂Δ[n]`. -/
theorem exists_iso_simplicial (Y : SimplicialObject SSet.{u}) (n : ℕ)
    [HasWeightedLimit (∂Δ[n] : SSet.{0}) Y] :
    let X : NUpleSimplicialSpace.{u} 1 := (Pi.eval (fun _ => SimplexCategory) 0).op ⋙ Y
    ∃ e : SimplicialObject.matchingObject n Y ≅
        matchingObject (multiSimplices 1).op X (op fun _ => ⦋n⦌),
      SimplicialObject.matchingMap n Y ≫ e.hom =
        matchingMap (multiSimplices 1).op X (op fun _ => ⦋n⦌) := by
  intro X
  obtain ⟨e, he⟩ := exists_iso_boundaryMaps_simplicial Y n
  refine ⟨e ≪≫ (matchingIso X _).symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, he]
  exact (Iso.comp_inv_eq _).2 (matchingMap_matchingIso X _).symm

/-- A map to a simplex that is not surjective factors through a face of codimension one. -/
theorem exists_face (b : SimplexCategory) {m : SimplexCategory} (z : m ⟶ b)
    (hz : ¬ Function.Surjective z.toOrderHom) :
    ∃ (c : SimplexCategory) (d : c ⟶ b) (y : m ⟶ c), Mono d ∧ c.len + 1 = b.len ∧ z = y ≫ d := by
  induction b using SimplexCategory.rec with | _ n
  cases n with
  | zero => exact absurd (fun x => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) hz
  | succ n =>
    obtain ⟨i, y, h⟩ := SimplexCategory.eq_comp_δ_of_not_surjective z hz
    exact ⟨⦋n⦌, SimplexCategory.δ i, y, inferInstance, rfl, h⟩

/-- **A boundary is determined by its faces**, the multi-simplices of degree one less than `a`: the
boundary of a square, say, by its edges. -/
theorem ext_of_faces {T : SSet.{u}} {x y : T ⟶ matchingObject (multiSimplices N).op X (op a)}
    (h : ∀ f : (multiSimplices N).op.MatchingCategory (op a),
      ∑ i, (f.obj.right.obj.unop i).len + 1 = ∑ i, (a i).len →
        x ≫ limit.π ((multiSimplices N).op.matchingForget (op a) ⋙ X) f =
          y ≫ limit.π ((multiSimplices N).op.matchingForget (op a) ⋙ X) f) : x = y := by
  classical
  refine limit.hom_ext fun g => ?_
  let z := faceOfMatching.{u} g
  obtain ⟨j, hj⟩ := (mem_representableBoundaryPresheaf_iff z.1).1 z.2
  have key : ∀ i, ∃ (c : SimplexCategory) (d : c ⟶ a i) (w : g.obj.right.obj.unop i ⟶ c), Mono d ∧
      c.len + (if i = j then 1 else 0) = (a i).len ∧ z.1.down i = w ≫ d := fun i => by
    by_cases hi : i = j
    · subst hi
      simpa using exists_face (a i) (z.1.down i) hj
    · exact ⟨a i, 𝟙 _, z.1.down i, inferInstance, by simp [hi], (Category.comp_id _).symm⟩
  choose c d w hd hc hw using key
  have hdeg : ∑ i, (c i).len + 1 = ∑ i, (a i).len := by
    rw [← Finset.sum_congr rfl fun i _ => hc i, Finset.sum_add_distrib]
    simp
  have hne : ¬ MorphismProperty.identities (Fin N → SimplexCategory)ᵒᵖ
      (Quiver.Hom.op (d : c ⟶ a)) := fun hid => by
    have eq_of : ∀ {b c : Fin N → SimplexCategory} (g : b ⟶ c),
        MorphismProperty.identities _ g → b = c := by
      rintro _ _ _ ⟨_⟩
      rfl
    have := eq_of (d : c ⟶ a) ((MorphismProperty.identities_op_iff _).1 hid)
    subst this
    omega
  let f : (multiSimplices N).op.MatchingCategory (op a) :=
    matchingMk _ (Quiver.Hom.op (d : c ⟶ a)) hd hne
  have hz : (representableBoundaryPresheaf.{u} a).toFunctor.map
      (Quiver.Hom.op (w : g.obj.right.obj.unop ⟶ c)) (faceOfMatching f) = z :=
    Subtype.ext (congrArg ULift.up (funext fun i => (hw i).symm))
  have hv : limit.π ((multiSimplices N).op.matchingForget (op a) ⋙ X) g =
      limit.π ((multiSimplices N).op.matchingForget (op a) ⋙ X) f ≫
        X.map (Quiver.Hom.op (w : g.obj.right.obj.unop ⟶ c)) :=
    (matchingIso_hom_value X a g).symm.trans
      ((congrArg (fun z => (matchingIso X a).hom ≫ boundaryValue X a z) hz).symm.trans
        (matchingIso_hom_map X a f _))
  rw [hv]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.map _) (h f hdeg)).trans
    (Category.assoc _ _ _))

/-- A multi-simplex of degree below that of `a`, as a multi-simplex of the boundary. -/
def ofDegree {m : Fin N → SimplexCategory} (f : m ⟶ a) (hm : ∑ i, (m i).len < ∑ i, (a i).len) :
    (representableBoundaryPresheaf.{u} a).toFunctor.obj (op m) :=
  ⟨⟨f⟩, m, 𝟙 m, f, hm, (Category.id_comp f).symm⟩

/-- **The boundary of a multi-simplex is not filled**: for the simplicial space which is the
boundary of the representable, the identity is a point of the matching object that no point of the
level `a` restricts to. -/
theorem not_surjective_boundary (ha : 0 < ∑ i, (a i).len) :
    ¬ Function.Surjective
      ((matchingMap (multiSimplices N).op (representableBoundary.{u} a) (op a)).app (op ⦋0⦌)) := by
  intro hs
  have hs' : Function.Surjective
      ((restrictToBoundary (representableBoundary.{u} a) a).app (op ⦋0⦌)) := by
    rw [← matchingMap_matchingIso]
    exact ((isIso_iff_bijective ((matchingIso (representableBoundary.{u} a) a).hom.app _)).1
      inferInstance).2.comp hs
  obtain ⟨⟨⟨c⟩, S, g, h, hS, hc : c = g ≫ h⟩, hφ⟩ := hs'
    { app := fun m => 𝟙 _
      naturality := fun _ _ _ => rfl }
  have key : ∀ (x : ∀ j, Fin ((a j).len + 1)) (j), (c j).toOrderHom (x j) = x j := fun x j => by
    let v : zeroIndex N ⟶ a := fun j => (⦋0⦌ : SimplexCategory).const (a j) (x j)
    have hv := congrArg
      (fun χ => (χ.app (op (zeroIndex N)) (ofDegree a v (by simpa using ha))).1.down) hφ
    exact congrArg (fun k => (k j).toOrderHom 0) hv
  have hid : ∀ j, g j ≫ h j = 𝟙 (a j) := fun j => by
    refine (congrFun hc j).symm.trans (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
    funext x
    have hx := key (Function.update (fun _ => 0) j x) j
    rwa [Function.update_self] at hx
  refine absurd (Finset.sum_le_sum fun j _ => ?_) (not_le_of_gt hS)
  have := IsSplitMono.mk' ⟨h j, hid j⟩
  exact SimplexCategory.len_le_of_mono (g j)

end Published2.ReedyMatchingSanity
