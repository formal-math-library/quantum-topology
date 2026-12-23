import Canon.HigherCat.NFold.Sanity
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.DiscreteDouble
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.Links3.HigherCat.GlobularExamples
import Canon.Published3.SegalSpace.GammaObject

/-!
# Tests for Γ-objects

* `ofSimplex_map_eq_iff`: the formula for Segal's functor; `ofSimplex_map_inner_face`: the inner
  face of the 2-simplex goes to the multiplication.
* `ofSimplices_obj_two`, `ofSimplices_map_inner_face`, `nonempty_ofSimplices_one_iso`: the version
  with two simplices on objects and on inner faces, and the version with one simplex.
* `entry_gammaConst`, `segalMap_comp_π`, `segalMap_gammaConst`: for a commutative monoid the entries
  are the entries of a tuple.
* `mul_gammaConst`, `isWeakEquivalence_mul_fst`: for a commutative monoid the multiplication relates
  a pair of elements to their sum, and for a symmetric monoidal n-fold Segal space the first leg of
  the multiplication is a weak equivalence.
* `mapObject_gammaConst`: a homomorphism of commutative monoids acts as it does on elements.
* `deloopingMap_id`, `deloopingMap_comp`, `deloopingMap_app`: deloopings of maps.
* `hasConstantObjects_const_iff`, `hasConstantObjects_iff_forall_map`,
  `hasConstantObjects_comp_discrete_iff`: the values are n-fold Segal spaces. This asks for the
  Segal conditions and, behind an index `0`, for weak homotopy equivalences, which for discrete
  levels are isomorphisms.
* `hasConstantObjects_barGamma`, `not_hasConstantObjects_horn`, `not_hasConstantObjects`,
  `isNUpleSegal_and_not_hasConstantObjects_outerBar`: an example, a Γ-object without the Segal
  condition, and two that are not essentially constant behind an index `0`.
* `hasConstantObjects_codiscreteGamma_and_not_isIso`: a symmetric monoidal complete 2-fold Segal
  space that is essentially and not strictly constant behind an index `0`.
-/

namespace Published3.GammaObjectSanity

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.NUpleSimplicialSpace GammaObject

/-- A monotone map `α` from `⦋n⦌` to `⦋m⦌` sends, under Segal's functor, an element `i` to the
element `j + 1` exactly when `i` lies above `α j` and not above `α (j + 1)`. -/
theorem ofSimplex_map_eq_iff {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (m + 1)) (j : Fin n) :
    (ofSimplex.map α.op).hom.toFun i = j.succ ↔
      α.toOrderHom j.castSucc < i ∧ i ≤ α.toOrderHom j.succ := by
  have hc : (Finset.univ.filter fun l => α.toOrderHom l < i).card ≤ n + 1 := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1)))
      fun l => α.toOrderHom l < i
  rw [← not_lt, lt_iff_val_lt_card α.toOrderHom i, lt_iff_val_lt_card α.toOrderHom i, Fin.val_succ,
    Fin.val_castSucc]
  change Fin.ofNat (n + 1) (Finset.univ.filter fun l => α.toOrderHom l < i).card = j.succ ↔ _
  rw [Fin.ext_iff, Fin.val_ofNat, Fin.val_succ]
  have hj := j.isLt
  rcases hc.lt_or_eq with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [h, Nat.mod_self]
    omega

/-- The inner face of the 2-simplex goes to the pointed map that gives the multiplication. -/
theorem ofSimplex_map_inner_face :
    ofSimplex.map (SimplexCategory.δ (1 : Fin 3)).op = SegalGamma.foldMorphism 2 := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases j <;> decide

/-- Two simplices of lengths `a` and `b` go to the pointed set with `a * b` elements besides the
base point. -/
theorem ofSimplices_obj_two (a b : ℕ) : (ofSimplices 2).obj (op ![⦋a⦌, ⦋b⦌]) = (a * b : ℕ) :=
  congrArg (a * ·) (mul_one b)

/-- The version with one simplex is Segal's functor. -/
theorem nonempty_ofSimplices_one_iso :
    Nonempty (ofSimplices 1 ≅
      (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ ofSimplex) :=
  ⟨NatIso.ofComponents (fun k => SegalGamma.smashRightOneIso.app (ofSimplex.obj (op (k.unop 0))))
    fun f => SegalGamma.smashRightOneIso.hom.naturality (ofSimplex.map (f.unop 0).op)⟩

/-- A map in each of two directions. -/
def pairMap {a b c d : SimplexCategory} (α : a ⟶ b) (β : c ⟶ d) :
    (![a, c] : Fin 2 → SimplexCategory) ⟶ ![b, d]
  | 0 => α
  | 1 => β

/-- An inner face in one of two directions merges the pairs that differ in this direction only. The
pairs of elements of `{1, 2}` are numbered in the order `(1, 1), (1, 2), (2, 1), (2, 2)`. -/
theorem ofSimplices_map_inner_face (i : Fin 5) :
    (show Fin 3 from ((ofSimplices 2).map
        (pairMap (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋2⦌)).op).hom.toFun i) =
          ![0, 1, 2, 1, 2] i ∧
      (show Fin 3 from ((ofSimplices 2).map
        (pairMap (𝟙 ⦋2⦌) (SimplexCategory.δ (1 : Fin 3))).op).hom.toFun i) =
          ![0, 1, 1, 2, 2] i := by
  revert i
  decide

section Monoid

variable {n : ℕ} {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]

/-- For a commutative monoid the entries of a Γ-object are the entries of a tuple. -/
theorem entry_gammaConst (m : ℕ) (i : Fin m) (a : Fin m → M) :
    objMap (entry ((gammaConst n).obj (AddCommMonCat.of M)) m i) a =
      gammaConst.ofElement n (op (zeroIndex n)) (a i) :=
  gammaConst_map_segalMorphism m i a _ _

/-- For a commutative monoid the pair of `a` and `b`, which has these entries, is related to the sum
of `a` and `b`. -/
theorem mul_gammaConst (a b : M) :
    let A := (gammaConst n).obj (AddCommMonCat.of M)
    let e := gammaConst.ofElement (M := M) n (op (zeroIndex n))
    objMap ((mul A).map WalkingSpan.Hom.fst ≫ Pi.π _ 0) ![a, b] = e a ∧
      objMap ((mul A).map WalkingSpan.Hom.fst ≫ Pi.π _ 1) ![a, b] = e b ∧
      objMap ((mul A).map WalkingSpan.Hom.snd) ![a, b] = e (a + b) :=
  ⟨(congrArg (objMap · _) (Pi.lift_π _ _)).trans (entry_gammaConst 2 0 ![a, b]),
    (congrArg (objMap · _) (Pi.lift_π _ _)).trans (entry_gammaConst 2 1 ![a, b]),
    gammaConst_map_fold ![a, b] _ _⟩

/-- A homomorphism of commutative monoids sends objects to their images. -/
theorem mapObject_gammaConst (φ : M →+ N) (a : M) :
    mapObject ((gammaConst n).map (AddCommMonCat.ofHom φ)) (gammaConst.ofElement n _ a) =
      gammaConst.ofElement n _ (φ a) :=
  rfl

end Monoid

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The components of the Segal map are the entries. -/
theorem segalMap_comp_π (m : ℕ) (i : Fin m) : segalMap A m ≫ Pi.π _ i = entry A m i :=
  Pi.lift_π _ _

/-- For a commutative monoid the Segal map sends a tuple to the family of its entries. -/
theorem segalMap_gammaConst {M : Type u} [AddCommMonoid M] (m : ℕ) (i : Fin m) (a : Fin m → M) :
    objMap (segalMap ((gammaConst n).obj (AddCommMonCat.of M)) m ≫ Pi.π _ i) a =
      gammaConst.ofElement n (op (zeroIndex n)) (a i) :=
  (congrArg (objMap · _) (segalMap_comp_π _ m i)).trans (entry_gammaConst m i a)

/-- For a symmetric monoidal n-fold Segal space the first leg of the multiplication is a levelwise
weak equivalence. -/
theorem isWeakEquivalence_mul_fst (hA : IsSymmetricMonoidal A)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((mul A).map WalkingSpan.Hom.fst).app k) := by
  let E := (evaluation (Fin n → SimplexCategory)ᵒᵖ SSet.{u}).obj k
  have e : E.map (segalMap A 2) ≫ piComparison E (fun _ => A.obj (1 : ℕ)) =
      Pi.lift fun β : Fin 2 => E.map (entry A 2 β) := Pi.hom_ext _ _ fun i => by
    rw [Category.assoc, piComparison_comp_π, Pi.lift_π, ← E.map_comp]
    exact congrArg E.map (Pi.lift_π _ _)
  exact (isWeakEquivalence_of_isIso (piComparison E fun _ : Fin 2 => A.obj (1 : ℕ))).of_comp_right
    (e ▸ hA.2 2 k)

/-- The map of deloopings of an identity is an identity. -/
theorem deloopingMap_id : deloopingMap (𝟙 A) = 𝟙 (deloopingSpace A) :=
  (deloopingSpaceFunctor n).map_id A

variable {A} {B C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The map of deloopings of a composite is the composite of the maps of deloopings. -/
theorem deloopingMap_comp (F : A ⟶ B) (G : B ⟶ C) :
    deloopingMap (F ≫ G) = deloopingMap F ≫ deloopingMap G :=
  (deloopingSpaceFunctor n).map_comp F G

/-- At the level `(l, k_1, …, k_n)` the map of deloopings is the component at `⟨l⟩`. -/
theorem deloopingMap_app (F : A ⟶ B) (l : ℕ) (k : Fin n → SimplexCategory) :
    (deloopingMap F).app (op (Fin.cons ⦋l⦌ k : Fin (n + 1) → SimplexCategory)) =
      (F.app (l : ℕ)).app (op k) :=
  rfl

/-! ### Values that are n-fold Segal spaces -/

/-- A constant Γ-object satisfies the condition exactly when its value is an n-fold Segal space. -/
theorem hasConstantObjects_const_iff (X : NUpleSimplicialSpace.{u} n) :
    HasConstantObjects ((Functor.const SegalGamma).obj X) ↔ IsNFoldSegal X :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- The condition says that the values satisfy the Segal conditions and that all maps between the
levels behind an index `0` are weak homotopy equivalences. -/
theorem hasConstantObjects_iff_forall_map (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    HasConstantObjects A ↔ (∀ m : ℕ, IsNUpleSegal (A.obj m)) ∧
      ∀ (m : ℕ) (j : Fin n) (k : Fin n → SimplexCategory) ⦃a b : Fin n → SimplexCategory⦄
        (f : a ⟶ b), IsWeakEquivalence ((A.obj m).map ((freezeFunctor j k).map f).op) :=
  forall_and.trans <| and_congr_right fun _ => forall₃_congr fun _ _ _ =>
    (isEssentiallyConstant_iff_forall_map _).trans
      ⟨fun h _ _ f => h f.op, fun h _ _ f => h f.unop⟩

/-- For discrete levels the condition says that the simplicial sets in each direction are strict
Segal and that the maps behind an index `0` are isomorphisms. -/
theorem hasConstantObjects_comp_discrete_iff
    (V : SegalGamma ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ Type u) :
    HasConstantObjects (V ⋙ (Functor.whiskeringRight _ _ _).obj discrete) ↔
      (∀ (m : ℕ) (j : Fin n) (k : Fin n → SimplexCategory),
        SSet.IsStrictSegal ((sliceFunctor j k).op ⋙ V.obj m)) ∧
      ∀ (m : ℕ) (j : Fin n) (k : Fin n → SimplexCategory) ⦃a b : Fin n → SimplexCategory⦄
        (f : a ⟶ b), IsIso ((V.obj m).map ((freezeFunctor j k).map f).op) :=
  (hasConstantObjects_iff_forall_map _).trans <|
    and_congr (forall_congr' fun _ => isNUpleSegal_comp_discrete_iff _) <|
      forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ =>
        isWeakEquivalence_discrete_map_iff_isIso _

/-- The values of the Γ-object of the iterated bar construction of a commutative monoid are n-fold
Segal spaces. -/
theorem hasConstantObjects_barGamma (n : ℕ) (M : Type u) [AddCommMonoid M] :
    HasConstantObjects ((barGamma n).obj (AddCommMonCat.of M)) :=
  (isSymmetricMonoidal_barGamma M).1

/-- The inner horn `Λ[2, 1]`, two composable arrows without a composite, does not satisfy the Segal
condition. -/
theorem not_hasConstantObjects_horn :
    ¬ HasConstantObjects
      ((Functor.const SegalGamma).obj (ofSimplicial.obj ((Λ[2, 1] : SSet.{u}) ⋙ discrete))) :=
  fun h => not_isStrictSegal_horn_two_one <| (isSegalSpace_comp_discrete_iff_isStrictSegal _).1 <|
    (isNFoldSegal_ofSimplicial_iff _).1 (h 0)

/-- The nerve of the natural numbers as an ordered monoid, placed in the second of two directions,
is not essentially constant behind an index `0`: at the index `0` of the first direction it has
inequalities. -/
theorem not_hasConstantObjects :
    ¬ HasConstantObjects (chainTuples ⋙ (Functor.whiskeringRight _ _ _).obj discrete) := fun h =>
  not_surjective_chainTuples <| ((isIso_iff_bijective _).1 <|
    ((hasConstantObjects_comp_discrete_iff _).1 h).2 1 0 (zeroIndex 2) (toZero fun _ => ⦋1⦌)).2

/-- Essential constancy is asked above all values of the earlier indices. The double bar
construction of the natural numbers, placed in the first and third of three directions, satisfies
the Segal conditions and is essentially constant behind an index `0` wherever the earlier indices
are `0`, but not above the index `1` of the first direction. -/
theorem isNUpleSegal_and_not_hasConstantObjects_outerBar :
    (∀ m : ℕ, IsNUpleSegal (outerBar.obj m)) ∧ ¬ HasConstantObjects outerBar :=
  ⟨fun _ => isNUpleSegal_outerBar _,
    fun h => not_isEssentiallyConstant_outerBar ((h 1).2 1 fun _ => ⦋1⦌)⟩

/-- Essential constancy is no strict constancy. Made into codiscrete categories, the tuples of
chains of natural numbers form a symmetric monoidal complete 2-fold Segal space, so that they are
essentially constant behind an index `0`; but a degeneracy map there is not an isomorphism, since
there are more chains of length one than numbers. -/
theorem hasConstantObjects_codiscreteGamma_and_not_isIso :
    HasConstantObjects (codiscreteGamma chainTuples) ∧
      ¬ IsIso (((codiscreteGamma chainTuples).obj (1 : ℕ)).map
        ((freezeFunctor 0 (zeroIndex 2)).map (toZero fun _ => ⦋1⦌)).op) :=
  ⟨(isSymmetricMonoidalComplete_codiscreteGamma chainTuples).1.1,
    not_isIso_codiscreteGamma_chainTuples⟩

end Published3.GammaObjectSanity
