import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal.Widening.CheckSpecialSegalMap
import Canon.AlgebraicTopology.SimplicialSpace.RezkModelStructure
import Canon.Lemmas.SimplicialPresheaf.Discrete
import Canon.Published3.HigherCategory.SmallPresentation
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Complete

/-!
# Tests of the presentations of infinity-categories

Diagrams of spaces of a given shape have a presentation, and so have the infinity-categories, by
complete Segal spaces. The infinity-category of all diagrams of a shape has internal homs. Triples
of spaces in which the inclusion of two of three points is made invertible have none.
-/

noncomputable section

namespace Published3

namespace SmallPresentationSanity

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open DiscretePresheaf

attribute [local instance] Over.cartesianMonoidalCategory

/-- The presentation of the infinity-category of all diagrams of spaces of the shape `J`: no map is
made invertible. -/
def diagrams (J : Type u) [SmallCategory J] : SmallPresentation.{u} where
  shape := J
  maps := ⊥
  isSmall := (MorphismProperty.isSmall_iff_eq_ofHoms _).2
    ⟨PEmpty, PEmpty.elim, PEmpty.elim, fun i => i.elim, by
      ext A B f
      simp only [MorphismProperty.ofHoms_iff, IsEmpty.exists_iff, iff_false]
      exact id⟩

/-- The presentation of the infinity-category of infinity-categories by complete Segal spaces. -/
def completeSegalSpaces : SmallPresentation.{0} where
  shape := SimplexCategoryᵒᵖ
  maps := SimplicialPresheaf.completeSegalMaps
  isSmall := by
    have : ∀ b : Bool, MorphismProperty.IsSmall.{0} (cond b
        (MorphismProperty.ofHoms fun p : ℕ × ℕ => SimplicialPresheaf.deltaSegalLocalizer p.1 p.2)
        (MorphismProperty.ofHoms fun _ : Unit => SimplicialPresheaf.completenessMap)) := by
      rintro (_ | _) <;> dsimp only [cond] <;> infer_instance
    rw [SimplicialPresheaf.completeSegalMaps, sup_eq_iSup]
    infer_instance

/-- The maps that this presentation makes invertible are the weak equivalences of Rezk's model
structure. -/
theorem localWeakEquivalences_completeSegalSpaces :
    SimplicialPresheaf.localWeakEquivalences completeSegalSpaces.maps =
      SimplicialPresheaf.rezkModelStructure.2.1 :=
  rfl

/-- The maps of a presentation form a small set, so they are never all the maps of diagrams, unless
the shape is empty. -/
theorem maps_ne_top (P : SmallPresentation.{u}) [Nonempty P.shape] : P.maps ≠ ⊤ := by
  intro h
  have := P.isSmall.small_toSet
  let φ : Type u → P.maps.toSet := fun T =>
    ⟨Arrow.mk (𝟙 ((Functor.const P.shape).obj (disc T))), h ▸ trivial⟩
  have hφ : Function.Injective φ := fun T T' e =>
    congrArg (fun f => (f.1.left.obj (Classical.arbitrary P.shape)).obj (op ⦋0⦌)) e
  exact not_small_type.{u, u} (small_of_injective hφ)

section InternalHoms

variable {J : Type u} [SmallCategory J]

/-- Diagrams of simplicial sets have exponentials. -/
@[instance_reducible]
def monoidalClosed (J : Type u) [SmallCategory J] : MonoidalClosed (J ⥤ SSet.{u}) :=
  have (F : Discrete J ⥤ SSet.{u}) : (Discrete.functor (id : J → J)).HasRightKanExtension F :=
    inferInstance
  Functor.functorCategoryMonoidalClosed J SSet.{u}

attribute [local instance] monoidalClosed

/-- The product with a simplicial set keeps monomorphisms. -/
theorem mono_whiskerLeft (A : SSet.{u}) {K L : SSet.{u}} (i : K ⟶ L) [Mono i] : Mono (A ◁ i) := by
  refine ⟨fun p q h => CartesianMonoidalCategory.hom_ext _ _ ?_ ((cancel_mono i).1 ?_)⟩
  · simpa using congrArg (· ≫ fst _ _) h
  · simpa using congrArg (· ≫ snd _ _) h

/-- The exponential of an injectively fibrant diagram is injectively fibrant. -/
theorem injectiveFibrations_ihom {A X : J ⥤ SSet.{u}}
    (hX : SimplicialPresheaf.injectiveFibrations J (terminal.from X)) :
    SimplicialPresheaf.injectiveFibrations J (terminal.from ((ihom A).obj X)) := by
  intro K L i hi
  refine ⟨fun {f g} _ => ?_⟩
  have hA : (SimplicialPresheaf.injectiveCofibrations J ⊓
      SimplicialPresheaf.injectiveWeakEquivalences J) (A ◁ i) :=
    ⟨fun j => have : Mono (i.app j) := hi.1 j; mono_whiskerLeft (A.obj j) (i.app j),
      fun j => SpecialGammaSegalMap.weakEquivalences_whiskerLeft (A.obj j) (hi.2 j)⟩
  obtain ⟨⟨l⟩⟩ := (hX _ hA).sq_hasLift (f := MonoidalClosed.uncurry f) (g := terminal.from _)
    ⟨terminal.hom_ext _ _⟩
  refine ⟨⟨MonoidalClosed.curry l.l, ?_, terminal.hom_ext _ _⟩⟩
  rw [← MonoidalClosed.curry_natural_left, l.fac_left, MonoidalClosed.curry_uncurry]

/-- A map to a product over the terminal diagram is determined by its two components. -/
theorem left_ext {W X : Over (𝟙_ (J ⥤ SSet.{u}))} {T : J ⥤ SSet.{u}} {p q : T ⟶ (W ⊗ X).left}
    (h1 : p ≫ (fst W X).left = q ≫ (fst W X).left)
    (h2 : p ≫ (snd W X).left = q ≫ (snd W X).left) : p = q := by
  have e : (Over.homMk p (toUnit_unique _ _) : Over.mk (toUnit T) ⟶ W ⊗ X) =
      Over.homMk q (toUnit_unique _ _) :=
    CartesianMonoidalCategory.hom_ext _ _ (Over.OverMorphism.ext h1) (Over.OverMorphism.ext h2)
  exact congrArg CommaMorphism.left e

/-- The first component of a map to a product over `c`. -/
theorem lift_left_fst {c : J ⥤ SSet.{u}} {T W X : Over c} (f : T ⟶ W) (g : T ⟶ X) :
    (lift f g).left ≫ (fst W X).left = f.left := by
  rw [← Over.comp_left, lift_fst]

/-- The second component of a map to a product over `c`. -/
theorem lift_left_snd {c : J ⥤ SSet.{u}} {T W X : Over c} (f : T ⟶ W) (g : T ⟶ X) :
    (lift f g).left ≫ (snd W X).left = g.left := by
  rw [← Over.comp_left, lift_snd]

/-- The exponential, as a diagram over the terminal one. -/
def homOver (X Y : Over (𝟙_ (J ⥤ SSet.{u}))) : Over (𝟙_ (J ⥤ SSet.{u})) :=
  Over.mk (toUnit ((ihom X.left).obj Y.left))

/-- The evaluation map of the exponential. -/
def evalOver (X Y : Over (𝟙_ (J ⥤ SSet.{u}))) : homOver X Y ⊗ X ⟶ Y :=
  Over.homMk (lift (snd (homOver X Y) X).left (fst (homOver X Y) X).left ≫
    (ihom.ev X.left).app Y.left) (toUnit_unique _ _)

/-- The value of the evaluation map at a map to the exponential and a map to `X`. -/
theorem lift_evalOver_left {X Y T : Over (𝟙_ (J ⥤ SSet.{u}))} (a : T ⟶ homOver X Y) (b : T ⟶ X) :
    (lift a b ≫ evalOver X Y).left =
      lift b.left a.left ≫ (ihom.ev X.left).app Y.left := by
  change (lift a b).left ≫ lift (snd (homOver X Y) X).left (fst (homOver X Y) X).left ≫
    (ihom.ev X.left).app Y.left = _
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (ihom.ev X.left).app Y.left)
    (by rw [comp_lift, lift_left_fst, lift_left_snd]))

/-- The product of two diagrams over the terminal one is their product. -/
def exchange (W X : Over (𝟙_ (J ⥤ SSet.{u}))) (D : J ⥤ SSet.{u}) :
    (W ⊗ X).left ⊗ D ≅ X.left ⊗ W.left ⊗ D where
  hom := lift (fst _ _ ≫ (snd W X).left) ((fst W X).left ▷ D)
  inv := lift ((lift (Over.homMk (snd _ _ ≫ fst _ _) (toUnit_unique _ _))
    (Over.homMk (fst _ _) (toUnit_unique _ _)) :
      Over.mk (toUnit (X.left ⊗ W.left ⊗ D)) ⟶ W ⊗ X).left) (snd _ _ ≫ snd _ _)
  hom_inv_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ (left_ext ?_ ?_) ?_
    · simp only [Category.assoc, lift_fst_assoc, lift_left_fst, Over.homMk_left, lift_snd_assoc,
        whiskerRight_fst, Category.id_comp]
    · simp only [Category.assoc, lift_left_snd, Over.homMk_left, lift_fst, Category.id_comp]
    · simp only [Category.assoc, lift_snd, lift_snd_assoc, whiskerRight_snd, Category.id_comp]
  inv_hom_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, lift_fst, lift_fst_assoc, lift_left_snd, Over.homMk_left,
        Category.id_comp]
    · simp only [Category.assoc, lift_snd_assoc, whiskerRight_fst, lift_fst_assoc, lift_left_fst,
        Over.homMk_left, Category.id_comp]
    · simp only [Category.assoc, whiskerRight_snd, lift_snd, Category.id_comp]

/-- The exponential represents the maps out of a product. -/
theorem bijective_lift_comp_evalOver (W X Y : Over (𝟙_ (J ⥤ SSet.{u}))) (K : SSet.{u}) :
    Function.Bijective fun h : cylinderOver W K ⟶ homOver X Y =>
      lift (cylinderOver.map (fst W X) (𝟙 K) ≫ h) (cylinderOver.proj _ _ ≫ snd W X) ≫
        evalOver X Y := by
  let E : (cylinderOver (W ⊗ X) K).left ≅ X.left ⊗ (cylinderOver W K).left :=
    exchange W X ((Functor.const J).obj K)
  have hE : E.hom = lift (cylinderOver.proj (W ⊗ X) K ≫ snd W X).left
      (cylinderOver.map (fst W X) (𝟙 K)).left := by
    refine congrArg (lift (cylinderOver.proj (W ⊗ X) K ≫ snd W X).left) ?_
    change _ = (fst W X).left ⊗ₘ (Functor.const J).map (𝟙 K)
    rw [CategoryTheory.Functor.map_id, tensorHom_id]
  have key : ∀ h : (cylinderOver W K).left ⟶ (ihom X.left).obj Y.left,
      (lift (cylinderOver.map (fst W X) (𝟙 K) ≫
          (Over.homMk h (toUnit_unique _ _) : _ ⟶ homOver X Y))
        (cylinderOver.proj _ _ ≫ snd W X) ≫ evalOver X Y).left =
          E.hom ≫ MonoidalClosed.uncurry h := by
    intro h
    rw [lift_evalOver_left, MonoidalClosed.uncurry_eq, ← Category.assoc, hE]
    exact congrArg (· ≫ _) (lift_whiskerLeft _ _ _).symm
  refine ⟨fun h h' e => ?_, fun k => ⟨Over.homMk (MonoidalClosed.curry (E.inv ≫ k.left))
    (toUnit_unique _ _), Over.OverMorphism.ext ?_⟩⟩
  · have e' := (key h.left).symm.trans ((congrArg CommaMorphism.left e).trans (key h'.left))
    exact Over.OverMorphism.ext (MonoidalClosed.uncurry_injective ((cancel_epi _).1 e'))
  · refine (key _).trans ?_
    rw [MonoidalClosed.uncurry_curry, Iso.hom_inv_id_assoc]

/-- **A slice with internal homs.** Diagrams of spaces of any shape have internal homs. -/
theorem hasInternalHomsOver_diagrams (J : Type u) [SmallCategory J] :
    (diagrams J).HasInternalHomsOver (𝟙_ (J ⥤ SSet.{u})) := by
  intro X Y _ hY
  have h := injectiveFibrations_ihom (A := X.left) hY.1.1
  refine ⟨homOver X Y, evalOver X Y,
    ⟨⟨h, fun _ _ _ h => h.elim⟩, fun A B i hi => ⟨fun {f g} _ => ?_⟩⟩, fun W _ => ?_⟩
  · obtain ⟨⟨l⟩⟩ := (h i hi).sq_hasLift (f := f) (g := terminal.from B) ⟨terminal.hom_ext _ _⟩
    exact ⟨⟨l.l, l.fac_left, toUnit_unique _ _⟩⟩
  · have : ∀ n, IsIso ((evaluationOver (evalOver X Y) W).app n) := fun n =>
      (isIso_iff_bijective _).2 (bijective_lift_comp_evalOver W X Y (SSet.stdSimplex.obj n.unop))
    have : IsIso (evaluationOver (evalOver X Y) W) := NatIso.isIso_of_isIso_app _
    exact SpecialGammaSegalMap.weakEquivalences_of_isIso (evaluationOver (evalOver X Y) W)

end InternalHoms


section Triples

/-- The diagram of three sets with one point at the places in `q` and none elsewhere. -/
def part (q : Fin 3 → Prop) : Discrete (Fin 3) ⥤ Type :=
  Discrete.functor fun i => PLift (q i)

/-- The inclusion of a part in a larger one. -/
def inclusion {q r : Fin 3 → Prop} (h : ∀ i, q i → r i) : part q ⟶ part r :=
  Discrete.natTrans fun i => ↾fun x => ⟨h i.as x.down⟩

/-- There is at most one map to a part. -/
theorem hom_part_ext {Z : Discrete (Fin 3) ⥤ SSet.{0}} {q : Fin 3 → Prop}
    (f g : Z ⟶ part q ⋙ Functor.const SimplexCategoryᵒᵖ) : f = g :=
  NatTrans.ext <| funext fun i => hom_ext_vertices (T := (part q).obj i) fun _ =>
    Subsingleton.elim (α := PLift (q i.as)) _ _

/-- Triples of spaces in which the inclusion of the last two of the three points is made invertible.
The local triples are those whose first space is contractible or one of whose other spaces is
empty. -/
def triples : SmallPresentation.{0} where
  shape := Discrete (Fin 3)
  maps := MorphismProperty.ofHoms fun _ : Unit =>
    Functor.whiskerRight (inclusion (q := fun i => i ≠ 0) (r := fun _ => True) fun _ _ => trivial)
      (Functor.const SimplexCategoryᵒᵖ)
  isSmall := inferInstance

/-- A part is local if it contains the first point or lacks one of the others. -/
theorem isLocal_part {q : Fin 3 → Prop} (hq : q 1 → q 2 → q 0) :
    SimplicialPresheaf.IsLocal triples.maps (part q ⋙ Functor.const SimplexCategoryᵒᵖ) := by
  have hsub : ∀ r, Subsingleton (part r ⟶ part q) := fun r => ⟨fun f g => by
    ext i x
    exact Subsingleton.elim (α := PLift (q i.as)) _ _⟩
  refine ⟨injectiveFibrations_disc _, ?_⟩
  rintro _ _ _ ⟨⟩
  refine (weakEquivalences_mappingSpacePrecomp_whiskerRight_iff _ _).2
    ⟨fun α β _ => (hsub _).elim _ _, fun β => ⟨inclusion fun i _ => ?_, (hsub _).elim _ _⟩⟩
  have h1 : q 1 := PLift.down (β.app ⟨1⟩ ⟨by decide⟩)
  have h2 : q 2 := PLift.down (β.app ⟨2⟩ ⟨by decide⟩)
  fin_cases i
  exacts [hq h1 h2, h1, h2]

/-- The triple of three points. -/
abbrev points : Discrete (Fin 3) ⥤ SSet.{0} :=
  part (fun _ => True) ⋙ Functor.const SimplexCategoryᵒᵖ

/-- A part, as a triple over the three points. -/
def partOver (q : Fin 3 → Prop) : Over points :=
  Over.mk (Functor.whiskerRight (inclusion fun _ _ => trivial) (Functor.const SimplexCategoryᵒᵖ) :
    part q ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ points)

/-- A local part is an object of the slice over the three points. -/
theorem isFibrantOver_partOver {q : Fin 3 → Prop} (hq : q 1 → q 2 → q 0) :
    triples.IsFibrantOver (c := points) (partOver q) := by
  refine ⟨isLocal_part hq, fun A B i hi => ⟨fun {f g} sq => ?_⟩⟩
  obtain ⟨⟨l⟩⟩ := (injectiveFibrations_disc (part q) i hi).sq_hasLift
    (f := f) (g := terminal.from B) ⟨terminal.hom_ext _ _⟩
  exact ⟨⟨l.l, l.fac_left, hom_part_ext _ _⟩⟩

/-- A triple of spaces with a point at each place in `q` receives a map from this part. -/
theorem nonempty_part_hom {q : Fin 3 → Prop} {Z : Discrete (Fin 3) ⥤ SSet.{0}}
    (h : ∀ i, q i → Nonempty ((Z.obj ⟨i⟩) _⦋0⦌)) :
    Nonempty (part q ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ Z) := by
  classical
  refine ⟨Discrete.natTrans fun i => if hi : q i.as then SSet.const (h i.as hi).some else
    { app n := ↾fun x => absurd (PLift.down (α := q i.as) x) hi
      naturality m n θ := by
        ext x
        exact absurd (PLift.down (α := q i.as) x) hi }⟩

/-- If the target of a weak equivalence has a vertex, then so has the source. -/
theorem nonempty_of_weakEquivalences {A B : SSet.{u}} {f : A ⟶ B} (hf : SSet.weakEquivalences f)
    (b : B _⦋0⦌) : Nonempty (A _⦋0⦌) := by
  by_contra h
  obtain ⟨g, -⟩ := exists_comp_eq hf (T := PEmpty.{u + 1})
    { app n := ↾fun x => (h ⟨A.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x⟩).elim
      naturality m n θ := by
        ext x
        exact (h ⟨A.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x⟩).elim }
  exact PEmpty.elim (g.app _ b)

/-- There is exactly one map over `c` from a diagram without simplices to any other diagram. -/
theorem nonempty_unique_hom {J : Type u} [SmallCategory J] {c : J ⥤ SSet.{u}} {Z : Over c}
    (h : ∀ i n, IsEmpty ((Z.left.obj i).obj n)) (Z' : Over c) : Nonempty (Unique (Z ⟶ Z')) := by
  have hsub : ∀ (A : J ⥤ SSet.{u}) (f g : Z.left ⟶ A), f = g := fun A f g => by
    ext i n x
    exact (h i n).elim x
  exact ⟨⟨⟨Over.homMk
    { app i :=
        { app n := ↾fun x => (h i n).elim x
          naturality m n θ := by
            ext x
            exact (h i m).elim x }
      naturality i j θ := by
        ext n x
        exact (h i n).elim x } (hsub _ _ _)⟩, fun f => Over.OverMorphism.ext (hsub _ _ _)⟩⟩

/-- **A slice without internal homs.** For triples in which the inclusion of the last two points is
made invertible, products do not distribute over sums: there is no internal hom from the first point
to the empty triple. -/
theorem not_hasInternalHomsOver_triples : ¬ triples.HasInternalHomsOver points := by
  intro H
  obtain ⟨H, e, ⟨hH, -⟩, he⟩ := H (partOver (· = 0)) (partOver fun _ => False)
    (isFibrantOver_partOver fun h _ => absurd h (by decide)) (isFibrantOver_partOver fun h _ => h)
  -- the internal hom has a vertex at the last two places
  have key : ∀ j : Fin 3, j ≠ 0 → Nonempty ((H.left.obj ⟨j⟩) _⦋0⦌) := by
    intro j hj
    have hw := he (partOver (· = j)) (isLocal_part fun h1 h2 => by rw [← h1] at h2; simp at h2)
    obtain ⟨⟨⟨k⟩, -⟩⟩ := nonempty_unique_hom
      (Z := cylinderOver (partOver (· = j) ⊗ partOver (· = 0)) Δ[0])
      (fun i n => ⟨fun x => by
        have h1 : i.as = j := PLift.down (((cylinderOver.proj _ _ ≫
          fst (partOver (· = j)) (partOver (· = 0))).left.app i).app n x)
        have h2 : i.as = 0 := PLift.down (((cylinderOver.proj _ _ ≫
          snd (partOver (· = j)) (partOver (· = 0))).left.app i).app n x)
        exact hj (h1.symm.trans h2)⟩) (partOver fun _ => False)
    obtain ⟨h⟩ := nonempty_of_weakEquivalences hw k
    exact ⟨(h.left.app ⟨j⟩).app _ ⟨⟨rfl⟩, SSet.stdSimplex.const 0 0 _⟩⟩
  obtain ⟨φ⟩ := nonempty_of_weakEquivalences (hH.2 _ ⟨()⟩)
    (vertexEquiv _ _ (nonempty_part_hom key).some)
  -- hence also at the first place, and the evaluation gives a vertex of the empty triple
  have x := (((vertexEquiv _ _).symm φ).app ⟨0⟩).app (op ⦋0⦌) ⟨trivial⟩
  obtain ⟨ψ⟩ := nonempty_part_hom (q := (· = 0)) (Z := H.left) fun i hi => ⟨hi ▸ x⟩
  have y := ((lift (Over.homMk ψ (hom_part_ext _ _)) (𝟙 (partOver (· = 0))) ≫ e).left.app ⟨0⟩).app
    (op ⦋0⦌) ⟨rfl⟩
  exact PLift.down y

/-- Over the empty triple there are internal homs. So the base matters. -/
theorem hasInternalHomsOver_triples_empty :
    triples.HasInternalHomsOver (part (fun _ => False) ⋙ Functor.const SimplexCategoryᵒᵖ) := by
  intro X Y _ hY
  refine ⟨Y, fst Y X, hY, fun W _ => ?_⟩
  have h : ∀ (W : Over (part (fun _ => False) ⋙ Functor.const SimplexCategoryᵒᵖ)) i n,
      IsEmpty ((W.left.obj i).obj n) := fun W i n => ⟨fun x => PLift.down ((W.hom.app i).app n x)⟩
  have : ∀ n, IsIso ((evaluationOver (fst Y X) W).app n) := fun n => by
    obtain ⟨h1⟩ := nonempty_unique_hom (h (cylinderOver W (SSet.stdSimplex.obj n.unop))) Y
    obtain ⟨h2⟩ := nonempty_unique_hom (h (cylinderOver (W ⊗ X) (SSet.stdSimplex.obj n.unop))) Y
    exact (isIso_iff_bijective _).2 ⟨fun f g _ => (h1.uniq f).trans (h1.uniq g).symm,
      fun g => ⟨h1.default, (h2.uniq _).trans (h2.uniq g).symm⟩⟩
  have : IsIso (evaluationOver (fst Y X) W) := NatIso.isIso_of_isIso_app _
  exact SpecialGammaSegalMap.weakEquivalences_of_isIso (evaluationOver (fst Y X) W)

end Triples

end SmallPresentationSanity

end Published3

end
