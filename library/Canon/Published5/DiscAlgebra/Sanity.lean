/-
Tests of the algebras over little discs and of the action of isometries on them.
-/
import Canon.InfinityCat.LittleCubesAlgebras.Sanity
import Canon.Lemmas.InfinityCat.CatTransfer.Localization
import Canon.Published5.DiscAlgebra
import Canon.Published5.LittleDiscs.Sanity

/-!
# Tests of the algebras over little discs and of the action of isometries on them

* The moved algebra has the values of the old one on the vertices, and on a morphism the value of
  the old one on the moved morphism.  The identity changes no algebra, and two isometries act one
  after the other.  An algebra that forgets the discs, such as a commutative one, is not changed.
* Isometries that a path joins take an algebra to equivalent algebras.
* The identity of little discs is an algebra of little discs in themselves.  An isometry takes it to
  the action of the isometry, so different isometries take it to different algebras.
* An isometry acts by an automorphism of the ∞-category of algebras.
* A monoid is an algebra over little discs of the line: two discs side by side multiply the left
  value by the right one.  The reflection of the line takes it to the opposite monoid, so it changes
  the algebra of a monoid that is not commutative.
-/

noncomputable section

namespace Published5.DiscAlgebraSanity

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat MonoidalCategory
open LittleDiscs LittleDiscsSanity DiscAlgebra

variable {n : ℕ} {P : SSet.{u}} {q : P ⟶ NFin.{u}}

/-! ### The action on algebras -/

theorem toMap_ofMap (F : LittleDiscsOperad.lift.{u} n ⟶ P)
    (hF : IsOperadMap (LittleDiscsOperad.liftProj n) q F) : (ofMap F hF).toMap = F :=
  (homVertexEquiv _ _).symm_apply_apply F

/-- Algebras are the maps of ∞-operads. -/
theorem toMap_injective : Function.Injective (toMap : DiscAlgebra n q → _) := fun _ _ h =>
  Subtype.ext ((homVertexEquiv _ _).symm.injective h)

variable (g h : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (A : DiscAlgebra n q)

theorem toMap_moved : (moved g A).toMap = (LittleDiscs.liftIso g).hom ≫ A.toMap :=
  toMap_ofMap _ _

/-- The identity of `ℝ^n` does not change an algebra. -/
theorem moved_refl : moved (.refl ℝ _) A = A := by
  refine toMap_injective ((toMap_moved _ A).trans ?_)
  exact (congrArg (· ≫ A.toMap) ((congrArg (SSet.uliftFunctor.{u, 0}.map) moveMap_refl).trans
    (SSet.uliftFunctor.{u, 0}.map_id _))).trans (Category.id_comp _)

/-- Two isometries act on algebras one after the other, the first one last. -/
theorem moved_trans : moved (g.trans h) A = moved g (moved h A) := by
  refine toMap_injective ((toMap_moved _ A).trans (Eq.trans ?_ (toMap_moved g _).symm))
  rw [toMap_moved]
  exact (congrArg (· ≫ A.toMap) ((congrArg (SSet.uliftFunctor.{u, 0}.map) (moveMap_trans g h)).trans
    (SSet.uliftFunctor.{u, 0}.map_comp _ _))).trans (Category.assoc _ _ _)

/-- The new algebra has the same value at the vertex of `⟨p⟩`. -/
theorem moved_vertex (p : ℕ) :
    (moved g A).toMap.app (op ⦋0⦌) (ULift.up (CoherentNerve.objVertex (discs n p))) =
      A.toMap.app (op ⦋0⦌) (ULift.up (CoherentNerve.objVertex (discs n p))) := by
  rw [toMap_moved]
  exact congrArg (fun x => A.toMap.app (op ⦋0⦌) (ULift.up x)) (moveMap_objVertex g (discs n p))

/-- A morphism of little discs acts on the new algebra as the moved morphism acts on the old one. -/
theorem moved_edge {p q : ℕ} (f : discs n p ⟶ discs n q) :
    (moved g A).toMap.app (op ⦋1⦌) (ULift.up (CoherentNerve.nerveEdge f).edge) =
      A.toMap.app (op ⦋1⦌) (ULift.up (CoherentNerve.nerveEdge (moveHom g f)).edge) := by
  rw [toMap_moved]
  exact congrArg (fun x => A.toMap.app (op ⦋1⦌) (ULift.up x)) (moveMap_nerveEdge g f)

/-- Isometries do not change an algebra that forgets the discs: one that factors through the
structure map to pointed finite sets, as the commutative algebras do. -/
theorem moved_of_factor (G : NFin.{u} ⟶ P)
    (hG : A.toMap = LittleDiscsOperad.liftProj.{u} n ≫ G) : moved g A = A := by
  refine toMap_injective ((toMap_moved g A).trans ?_)
  rw [hG, ← Category.assoc, liftIso_hom_comp_liftProj]

/-- A natural equivalence over a base stays one in a larger universe, followed by a map that
respects the base. -/
theorem areNaturallyEquivalentOver_uliftMap_comp {C D B : SSet.{0}} {p : D ⟶ B} {F G : C ⟶ D}
    (h : AreNaturallyEquivalentOver p F G) {P S : SSet.{u}} {q : P ⟶ S} [InnerFibration q]
    (A : SSet.uliftFunctor.{u}.obj D ⟶ P)
    (hA : ∀ d x y, p.app d x = p.app d y → q.app d (A.app d ⟨x⟩) = q.app d (A.app d ⟨y⟩)) :
    AreNaturallyEquivalentOver q (SSet.uliftFunctor.{u}.map F ≫ A)
      (SSet.uliftFunctor.{u}.map G ≫ A) := by
  obtain ⟨H, rfl, rfl, hH, hi⟩ := h.exists_invertibleTransformation
  have hi' := CatTransfer.isInvertibleTransformation_uliftTransformation.{u} hi
  refine areNaturallyEquivalentOver_of_transformation
    (CatTransfer.uliftTransformation.{u} H ≫ A) ?_ ?_ ?_ fun k => ?_
  · rw [← Category.assoc, CatTransfer.ι₀_uliftTransformation]
  · rw [← Category.assoc, CatTransfer.ι₁_uliftTransformation]
  · ext d z
    exact hA d _ _ (congrArg (fun K => K.app d ((z.1.down,
      stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2)) : (C ⊗ Δ[1] : SSet).obj d)) hH)
  · refine isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map A) ?_ ((hi' k).map A)
    exact (SSet.yonedaEquiv_comp _ A).symm.trans
      (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))

/-- Isometries that a path joins take an algebra to equivalent algebras. -/
theorem areNaturallyEquivalentOver_moved [InnerFibration q]
    (γ : unitInterval → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hγ : ∀ v, Continuous fun t => γ t v) :
    AreNaturallyEquivalentOver q (moved (γ 0) A).toMap (moved (γ 1) A).toMap := by
  rw [toMap_moved, toMap_moved]
  refine areNaturallyEquivalentOver_uliftMap_comp (areNaturallyEquivalentOver_moveMap γ hγ)
    A.toMap fun d x y hxy => ?_
  have h (z) := congrArg (fun K => K.app d ⟨z⟩) A.isOperadMap_toMap.1
  exact (h x).trans ((congrArg (fun y => (y ⋙ LittleCubesOperad.liftFinPtd :
    ComposableArrows FinPtd.{u} _)) hxy).trans (h y).symm)

/-- The algebra of little discs in little discs themselves: the identity. -/
def tautological (n : ℕ) : DiscAlgebra n (LittleDiscsOperad.liftProj.{u} n) :=
  ofMap (𝟙 _) ⟨Category.id_comp _, fun _ h => h⟩

/-- The tautological algebra, moved by an isometry, is the action of the isometry on little
discs. -/
theorem toMap_moved_tautological :
    (moved g (tautological.{u} n)).toMap = (LittleDiscs.liftIso g).hom :=
  (toMap_moved g _).trans ((congrArg (_ ≫ ·) (toMap_ofMap _ _)).trans (Category.comp_id _))

/-- So different isometries move it to different algebras. -/
theorem moved_tautological_injective (n : ℕ) :
    Function.Injective fun g => moved g (tautological.{u} n) := by
  intro g h hgh
  have h₁ := (toMap_moved_tautological g).symm.trans
    ((congrArg toMap hgh).trans (toMap_moved_tautological h))
  refine moveMap_injective n ?_
  ext d x
  exact congrArg (fun F => (F.app d (ULift.up x)).down) h₁

/-! ### The ∞-category of algebras -/

section Restriction

variable {O O' P : SSet.{u}} {p : O ⟶ NFin.{u}} {p' : O' ⟶ NFin.{u}} {q : P ⟶ NFin.{u}}

theorem pre_homVertexEquiv {X : SSet.{u}} (f : O ⟶ O') (F : O' ⟶ X) :
    ((MonoidalClosed.pre f).app X).app (op ⦋0⦌) (homVertexEquiv O' X F) =
      homVertexEquiv O X (f ≫ F) :=
  rfl

/-- Restriction along an isomorphism of operads keeps algebras, in every dimension. -/
theorem pre_mem_operadAlgebras (e : O ≅ O') (he : e.hom ≫ p' = p) {d : SimplexCategoryᵒᵖ}
    {x : ((ihom O').obj P).obj d} (hx : x ∈ (operadAlgebras p' q).obj d) :
    ((MonoidalClosed.pre e.hom).app P).app d x ∈ (operadAlgebras p q).obj d := by
  refine ⟨?_, fun v => ?_⟩
  · obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx.1
    have h₁ : ((ihom O).obj NFin.{u}).map f.op (homVertexEquiv O NFin.{u} p) =
        ((MonoidalClosed.pre e.hom).app NFin.{u}).app d
          (((ihom O').obj NFin.{u}).map f.op (homVertexEquiv O' NFin.{u} p')) := by
      rw [NatTrans.naturality_apply, ← he]
      rfl
    have h₂ := congrArg (fun F => F.app d x) ((MonoidalClosed.pre e.hom).naturality q)
    exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨f, h₁.trans ((congrArg _ hf).trans h₂)⟩
  · obtain ⟨F, hF⟩ := (homVertexEquiv _ _).surjective (((ihom O').obj P).map v.op x)
    have h := hx.2 v
    rw [← hF] at h
    have h' : ((ihom O).obj P).map v.op (((MonoidalClosed.pre e.hom).app P).app d x) =
        homVertexEquiv _ _ (e.hom ≫ F) := by
      rw [← NatTrans.naturality_apply, ← hF]
      exact pre_homVertexEquiv e.hom F
    rw [h']
    change InfinityCat.IsOperadMap _ _ ((homVertexEquiv _ _).symm _) at h ⊢
    rw [Equiv.symm_apply_apply] at h ⊢
    exact isOperadMap_iso_hom_comp e he h

/-- Restriction of algebras along an isomorphism of operads. -/
def restrict (e : O ≅ O') (he : e.hom ≫ p' = p) :
    (operadAlgebras p' q : SSet.{u}) ⟶ operadAlgebras p q :=
  Subcomplex.lift ((operadAlgebras p' q).ι ≫ (MonoidalClosed.pre e.hom).app P) (by
    rintro d _ ⟨x, rfl⟩
    exact pre_mem_operadAlgebras e he x.2)

/-- Isomorphic operads have isomorphic ∞-categories of algebras. -/
def restrictIso (e : O ≅ O') (he : e.hom ≫ p' = p) :
    (operadAlgebras p' q : SSet.{u}) ≅ operadAlgebras p q where
  hom := restrict e he
  inv := restrict e.symm ((Iso.inv_comp_eq e).2 he.symm)
  hom_inv_id := by
    ext d x
    refine Subtype.ext ?_
    have h : (MonoidalClosed.pre e.hom).app P ≫ (MonoidalClosed.pre e.inv).app P = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.inv_hom_id, MonoidalClosed.pre_id,
        NatTrans.id_app]
    exact congrArg (fun F => F.app d x.1) h
  inv_hom_id := by
    ext d x
    refine Subtype.ext ?_
    have h : (MonoidalClosed.pre e.inv).app P ≫ (MonoidalClosed.pre e.hom).app P = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.hom_inv_id, MonoidalClosed.pre_id,
        NatTrans.id_app]
    exact congrArg (fun F => F.app d x.1) h

end Restriction

/-- The action of an isometry on algebras is the action on vertices of an automorphism of the
∞-category of algebras over little discs. -/
theorem restrictIso_vertex (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (A : DiscAlgebra n q) :
    (restrictIso (q := q) (LittleDiscs.liftIso g)
      (liftIso_hom_comp_liftProj g)).hom.app (op ⦋0⦌) A = moved g A := by
  refine Subtype.ext (Eq.trans ?_ (pre_homVertexEquiv (LittleDiscs.liftIso g).hom A.toMap))
  exact congrArg (((MonoidalClosed.pre (LittleDiscs.liftIso g).hom).app P).app (op ⦋0⦌))
    ((homVertexEquiv _ _).apply_symm_apply A.1).symm

/-! ### Monoids, and the reflection of the line -/

open LittleCubesAlgebrasSanity (sets)

/-- Little discs of the line are little intervals, in any universe. -/
def lineLift : LittleDiscsOperad.lift.{u} 1 ≅ LittleCubesOperad.lift.{u} 1 :=
  SSet.uliftFunctor.{u, 0}.mapIso operadLineIso

theorem lineLift_hom_comp_liftProj :
    lineLift.hom ≫ LittleCubesOperad.liftProj.{u} 1 = LittleDiscsOperad.liftProj.{u} 1 := by
  ext d x
  exact congrArg (fun y => (y ⋙ LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{u} _))
    (congrArg (fun F => F.app d x.down) operadLineIso_hom_comp_proj)

/-- The algebras over little discs of the line are the `E_1`-algebras. -/
def algebrasLineIso (C : SymmetricMonoidalInfinityCategory.{u}) :
    (littleCubesAlgebras 1 C : SSet.{u}) ≅
      operadAlgebras (LittleDiscsOperad.liftProj.{u} 1) C.proj :=
  restrictIso lineLift lineLift_hom_comp_liftProj

/-- A monoid as an algebra over little discs of the line in sets with the cartesian product: the
values in the discs of an operation are multiplied from left to right. -/
def ofMonoid (M : Type) (m : Monoid M) : DiscAlgebra 1 sets.proj :=
  ofMap (lineLift.hom ≫ TypeProd.monoidAlgebra M) (isOperadMap_iso_hom_comp lineLift
    lineLift_hom_comp_liftProj (TypeProd.isOperadMap_monoidAlgebra M))

/-- The reversed multiplication of a monoid `M`, that of the opposite monoid: the product of `a`
and `b` is `b * a`. -/
abbrev reversed {M : Type} (_m : Monoid M) : Monoid M :=
  (MulOpposite.opEquiv : M ≃ Mᵐᵒᵖ).monoid

/-- A product in the reversed order is the product of the reversed list. -/
theorem prod_reversed {M : Type} (m : Monoid M) (l : List M) :
    @List.prod M (reversed m).toMul (reversed m).toOne l = l.reverse.prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, ← ih]
    rfl

/-- The reflection reverses the order of the intervals of an operation. -/
theorem fibreList_moveHom_neg {p q : ℕ} (f : discs 1 p ⟶ discs 1 q) (j : Fin q) :
    TypeProd.fibreList (homHomeo p q (moveHom (.neg ℝ) f)) j =
      (TypeProd.fibreList (homHomeo p q f) j).reverse := by
  have hi : ∀ i, (homHomeo p q (moveHom (.neg ℝ) f)).index i = (homHomeo p q f).index i := by
    intro i
    change (slotHomeo q (Slot.move (.neg ℝ) (f.1 i))).index = (slotHomeo q (f.1 i)).index
    rcases f.1 i with u | ⟨k, d⟩ <;> rfl
  refine TypeProd.fibreList_eq _ _ _ (fun i => ?_) (List.pairwise_reverse.2 ?_)
  · rw [List.mem_reverse, TypeProd.mem_fibreList, hi]
  · refine (TypeProd.pairwise_fibreList _ j).imp_of_mem fun {i i'} h h' hlt => ?_
    rw [TypeProd.mem_fibreList] at h h'
    have hc : ∀ i, (homHomeo p q f).index i = some j →
        TypeProd.centre ((homHomeo p q (moveHom (.neg ℝ) f)).1 i) =
          -TypeProd.centre ((homHomeo p q f).1 i) := by
      intro i h
      change (slotHomeo q (f.1 i)).index = some j at h
      change TypeProd.centre (slotHomeo q (Slot.move (.neg ℝ) (f.1 i))) =
        -TypeProd.centre (slotHomeo q (f.1 i))
      rcases hf : f.1 i with u | ⟨k, d⟩
      · rw [hf] at h
        exact (Option.some_ne_none _ h.symm).elim
      · rfl
    rw [hc i h, hc i' h']
    exact neg_lt_neg hlt

/-- The reflection does not change the map of pointed sets of an operation. -/
theorem index_moveHom_neg {p q : ℕ} (f : discs 1 p ⟶ discs 1 q) :
    (homHomeo p q (moveHom (.neg ℝ) f)).index = (homHomeo p q f).index := funext fun i => by
  change (slotHomeo q (Slot.move (.neg ℝ) (f.1 i))).index = (slotHomeo q (f.1 i)).index
  rcases f.1 i with u | ⟨k, d⟩ <;> rfl

/-- Multiplying from left to right along the reflected intervals is multiplying in the reversed
order along the intervals. -/
theorem monoidFunctor_map_moveHom_neg (M : Type) (m : Monoid M) {p q : ℕ}
    (f : discs 1 p ⟶ discs 1 q) :
    (TypeProd.monoidFunctor M).map (X := intervals p) (Y := intervals q)
        (homHomeo p q (moveHom (.neg ℝ) f)) =
      (@TypeProd.monoidFunctor M (reversed m)).map (X := intervals p) (Y := intervals q)
        (homHomeo p q f) := by
  refine TypeProd.hom_ext (index_moveHom_neg f) fun (j : Fin q) x => ?_
  change ((TypeProd.fibreList (homHomeo p q (moveHom (.neg ℝ) f)) j).map _).prod =
    @List.prod M (reversed m).toMul (reversed m).toOne _
  rw [fibreList_moveHom_neg, prod_reversed, ← List.map_reverse]
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  have h := TypeProd.mem_fibreList.1 (List.mem_reverse.1 hi)
  refine (dif_pos ((congrFun (index_moveHom_neg f) i).trans h)).trans (Eq.trans ?_ (dif_pos h).symm)
  rfl

/-- The reflection of the line takes the algebra of a monoid to that of the opposite monoid. -/
theorem moved_neg_ofMonoid (M : Type) (m : Monoid M) :
    moved (.neg ℝ) (ofMonoid M m) = ofMonoid M (reversed m) := by
  refine toMap_injective ((toMap_moved _ _).trans ?_)
  rw [ofMonoid, ofMonoid, toMap_ofMap, toMap_ofMap]
  ext d x
  change CoherentNerve.toNerveApp (TypeProd.isConstantOnEdges_monoidFunctor M) d.unop.len
      (EnrichedFunctor.comp SSet (EnrichedFunctor.comp SSet x.down (moveFunctor (.neg ℝ)))
        toIntervals) =
    CoherentNerve.toNerveApp (@TypeProd.isConstantOnEdges_monoidFunctor M (reversed m)) d.unop.len
      (EnrichedFunctor.comp SSet x.down toIntervals)
  unfold CoherentNerve.toNerveApp
  congr 1
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  let S : EnrichedFunctor SSet.{0} _ (LittleDiscs 1) := x.down
  let e := CoherentNerve.edgePath i j (leOfHom f)
  have h : (CoherentNerve.underlying (EnrichedFunctor.comp SSet
      (EnrichedFunctor.comp SSet S (moveFunctor (.neg ℝ))) toIntervals)).map e =
        homHomeo _ _ (moveHom (.neg ℝ) ((CoherentNerve.underlying S).map e)) :=
    (CoherentNerve.underlying_comp_map _ toIntervals e).trans ((underlying_toIntervals_map _).trans
      (congrArg (homHomeo _ _) ((CoherentNerve.underlying_comp_map S (moveFunctor (.neg ℝ)) e).trans
        (underlying_moveFunctor_map (.neg ℝ) _))))
  have h' : (CoherentNerve.underlying (EnrichedFunctor.comp SSet S toIntervals)).map e =
      homHomeo _ _ ((CoherentNerve.underlying S).map e) :=
    (CoherentNerve.underlying_comp_map S toIntervals e).trans (underlying_toIntervals_map _)
  exact (congrArg (TypeProd.monoidFunctor M).map h).trans
    ((monoidFunctor_map_moveHom_neg M m _).trans
      (congrArg (@TypeProd.monoidFunctor M (reversed m)).map h').symm)

/-- The multiplication of a monoid as a map out of a product of two factors. -/
def mulHom (M : Type) (_m : Monoid M) : (⟨2, fun _ => M⟩ : TypeProd) ⟶ ⟨1, fun _ => M⟩ :=
  ⟨fun _ => some (0 : Fin 1), fun j x => x (0 : Fin 2) (congrArg some (Subsingleton.elim _ j)) *
    x (1 : Fin 2) (congrArg some (Subsingleton.elim _ j))⟩

/-- In the algebra of a monoid two discs side by side multiply the left value by the right one. -/
theorem ofMonoid_leftRight (M : Type) (m : Monoid M) :
    (ofMonoid M m).toMap.app (op ⦋1⦌) (ULift.up (CoherentNerve.nerveEdge leftRight).edge) =
      ComposableArrows.mk₁ (mulHom M m) := by
  have h := (CoherentNerve.nerveEdge_map toIntervals leftRight).trans
    (congrArg (fun f : intervals 2 ⟶ intervals 1 => (CoherentNerve.nerveEdge f).edge)
      (underlying_toIntervals_map leftRight))
  rw [ofMonoid, toMap_ofMap]
  refine (congrArg (fun x => (TypeProd.monoidAlgebra M).app (op ⦋1⦌) (ULift.up x)) h).trans
    ((TypeProd.monoidAlgebra_edge M (homHomeo 2 1 leftRight)).trans (congrArg _ ?_))
  refine TypeProd.hom_ext (funext fun (i : Fin 2) => ?_) fun (j : Fin 1) x => ?_
  · fin_cases i <;> rfl
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    have hi : ∀ i : Fin 2, (homHomeo 2 1 leftRight).index i = some (0 : Fin 1) := fun i => by
      fin_cases i <;> rfl
    have hL : TypeProd.fibreList (homHomeo 2 1 leftRight) 0 = [0, 1] := by
      refine TypeProd.fibreList_eq _ _ _ (fun i => ⟨fun _ => hi i, fun _ => ?_⟩)
        (List.pairwise_pair.2 ?_)
      · fin_cases i <;> simp
      · change (-1 / 2 : ℝ) < 1 / 2
        norm_num
    change TypeProd.orderedProd M (homHomeo 2 1 leftRight) 0 x = _
    unfold TypeProd.orderedProd
    rw [hL, List.map_cons, List.map_singleton, List.prod_pair]
    exact congrArg₂ (· * ·) (dif_pos (hi 0)) (dif_pos (hi 1))

/-- The reflection changes the algebra of a monoid that is not commutative. -/
theorem moved_neg_ofMonoid_ne (M : Type) (m : Monoid M) (a b : M) (hab : a * b ≠ b * a) :
    moved (.neg ℝ) (ofMonoid M m) ≠ ofMonoid M m := by
  intro h
  rw [moved_neg_ofMonoid] at h
  have h₁ := congrArg (fun A : DiscAlgebra 1 sets.proj =>
    A.toMap.app (op ⦋1⦌) (ULift.up (CoherentNerve.nerveEdge leftRight).edge)) h
  have h₂ := (ofMonoid_leftRight M (reversed m)).symm.trans (h₁.trans (ofMonoid_leftRight M m))
  have h₃ : mulHom M (reversed m) = mulHom M m :=
    (Arrow.mk_inj (T := TypeProd) _ _).1 (congrArg ComposableArrows.arrowEquiv h₂)
  exact hab (TypeProd.map_eq_of_eq h₃ (0 : Fin 1) fun i _ => ![a, b] i).symm

end Published5.DiscAlgebraSanity

end
