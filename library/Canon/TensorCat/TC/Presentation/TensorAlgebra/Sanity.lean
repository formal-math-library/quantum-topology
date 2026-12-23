/-
Tests for finite tensor categories and finite bimodule categories as algebras in the bicategory of
finitely cocomplete linear categories.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Compatible.FirstRow
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.SymmetricMonoidal
import Canon.Lemmas.ComparisonTheorems.TCPresentation.TensorAlgebra.Ends
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.TruthValuesAlgebra
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Published2.GradedVect.PushforwardBimodule
import Canon.TensorCat.TC.Presentation.ChainRows
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# Tests for `tensorAlgebra` and `bimoduleAlgebra`

A finite tensor category `C`, as a functor on the opposite of the simplex category, has at every
monotone map `γ` from `[m]` to `[n]` a functor from `Cⁿ` to `Cᵐ`, and at two composable monotone
maps a natural isomorphism.  A bimodule category has the same at the ordinals over `[1]`.

* The functor at `γ` multiplies the objects over the intervals of `γ`, from the left; so the maps
  that select one interval are the projections, the map from `[1]` to the ends of `[2]` is the
  tensor product, and the map from `[1]` to `[0]` is the unit object.
* The two ways to go from `[1]` to the ends of `[3]` through `[2]` are compared with the associator,
  and the two ways to go from `[1]` to `[1]` through `[2]` with the unitors.
* For a bimodule category the same maps give the two actions, their associators and unitors and the
  middle associator.
* A bimodule category is restricted at the two ends of `[1]` to the tensor categories that act on
  it.
* The algebras in `Rex_k` are the maps over the cut functor that preserve inert maps.
* The algebra of the vector spaces graded by a finite group multiplies lines as the group multiplies
  their degrees, and a homomorphism of finite groups gives a bimodule.
-/

namespace ComparisonTheorems.TCPresentation

namespace TensorAlgebraSanity

universe w u

open CategoryTheory Limits Simplicial SSet Opposite MonoidalCategory

open InfinityCat Published2.DuskinNerve TensorCat HasRightExactComposition

attribute [local instance] preadditiveCollageHom linearCollageHom

variable {n m p : ℕ} {k : Type w} [Field k]

/-- A finite linear category as a finitely cocomplete linear category. -/
noncomputable def rexOf (A : Type (w + 1)) [Category.{w} A] [Preadditive A] [Linear k A]
    [IsFiniteAbelian k A] : RexCat.{w, w, w + 1} k where
  carrier := A
  hasFiniteColimits := HigherFusion.hasFiniteColimits_of_isFiniteAbelian k A
  essentiallySmall := HigherFusion.essentiallySmall_of_isFiniteAbelian k A

/-! ### Tensor categories -/

section Tensor

variable (C : FinTensorCat.{w, w, w + 1} k)

/-- The ordinal `[n]` with its map to `[0]`. -/
abbrev toPoint (n : ℕ) : ⦋n⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0

/-- The value at the ordinal `[n]` is the family of `n` copies of `C`. -/
theorem obj_toPoint (n : ℕ) :
    (Diagram.homEquiv.symm (tensorAlgebra C).toHom).obj (ordinalVertex (toPoint n)) =
      ⟨n, fun _ => rexOf C.carrier⟩ :=
  rfl

/-- The functor from `Cⁿ` to `Cᵐ` that the algebra `C` has at a monotone map from `[m]` to `[n]`. -/
noncomputable def functor (γ : ⦋m⦌ ⟶ ⦋n⦌) : (Fin n → C.carrier) ⥤ (Fin m → C.carrier) :=
  ((Diagram.homEquiv.symm (tensorAlgebra C).toHom).map (ordinalEdge (toPoint n) γ)).functor

set_option smartUnfolding false in
/-- The functor at `γ` composes the variables in each interval that `γ` cuts out. -/
theorem functor_eq (γ : ⦋m⦌ ⟶ ⦋n⦌) :
    functor C γ = Str.coarsen (fun _ => MonoidalSingleObj.star C.carrier) γ.toOrderHom := by
  with_unfolding_all exact cells_map_functor (hasRightExactComposition_single C) (toPoint n) γ

/-- Equal words between equal ends compose to the same functor. -/
theorem compose_congr {D : Type (w + 1)} [Category.{w} D] [MonoidalCategory D]
    {i j i' j' : Fin (n + 1)} (hi : i = i') (hj : j = j')
    {v : FreeBicategory.Hom (B := Chain n) i j} {v' : FreeBicategory.Hom (B := Chain n) i' j'}
    (h : v ≍ v') : (Str.compose (fun _ => MonoidalSingleObj.star D) v : (Fin n → D) ⥤ D) =
      Str.compose (fun _ => MonoidalSingleObj.star D) v' := by
  subst hi hj h
  rfl

/-- The functor at the map from `[1]` to `[n]` that selects an interval is the projection to this
interval. -/
theorem functor_mkOfSucc (t : Fin n) :
    functor C (SimplexCategory.mkOfSucc t) ⋙ Pi.eval _ 0 = Pi.eval _ t := by
  rw [functor_eq]
  exact compose_congr rfl rfl (heq_of_eq (Chain.word_step t))

/-- The functor at the map from `[1]` to the ends of `[2]` is the tensor product. -/
theorem functor_two : functor C (SimplexCategory.δ (1 : Fin 3)) ⋙ Pi.eval _ 0 =
    (Pi.eval _ 0).prod' (Pi.eval _ 1) ⋙ tensor C.carrier := by
  refine (cells_map_two (hasRightExactComposition_single C) (toPoint 2)).trans ?_
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun (c d : Fin 2 → C.carrier) (f : c ⟶ d) =>
    heq_of_eq (tensorHom_def (f 0) (f 1)).symm

/-- The functor at the map from `[1]` to `[0]` is the unit object. -/
theorem functor_zero (γ : ⦋1⦌ ⟶ ⦋0⦌) :
    functor C γ ⋙ Pi.eval _ 0 = (Functor.const _).obj (𝟙_ C.carrier) := by
  rw [functor_eq]
  have h : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim i 0
  exact compose_congr (h _) (h _) ((Chain.word_heq (h _) (h _) _ le_rfl).trans
    (heq_of_eq (Chain.word_self _)))

/-- The product of a list of objects of a monoidal category, bracketed from the left. -/
def product {D : Type u} [Category.{w} D] [MonoidalCategory D] (l : List D) : D :=
  match l with
  | [] => 𝟙_ D
  | c :: l => l.foldl (fun x y => x ⊗ y) c

/-- The product of a longer list is the product of the list, times its last member. -/
theorem product_concat {D : Type u} [Category.{w} D] [MonoidalCategory D] {l : List D} (h : l ≠ [])
    (c : D) : product (l ++ [c]) = product l ⊗ c := by
  obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil h
  exact List.foldl_append

/-- An interval of a list that ends one place later has one member more. -/
theorem extract_ofFn_succ {D : Type*} (c : Fin n → D) {i : ℕ} (t : Fin n) (h : i ≤ t) :
    (List.ofFn c).extract i (t + 1) = (List.ofFn c).extract i t ++ [c t] := by
  rw [List.extract_eq_drop_take', List.extract_eq_drop_take',
    ← List.take_append_getElem (by simp), List.drop_append_of_le_length (by simp; omega)]
  simp

/-- An interval of a list with different ends is not empty. -/
theorem extract_ofFn_ne_nil {D : Type*} (c : Fin n → D) {i : ℕ} (t : Fin n) (h : i < t) :
    (List.ofFn c).extract i t ≠ [] := by
  rw [← List.length_pos_iff]
  simp
  omega

/-- The word of an interval composes to the product of the objects in the interval. -/
theorem liftHom_word {D : Type (w + 1)} [Category.{w} D] [MonoidalCategory D] (c : Fin n → D)
    {i j : Fin (n + 1)} (h : i ≤ j) :
    FreeBicategory.liftHom (Str.toPrefunctor (a := fun _ : Fin (n + 1) => MonoidalSingleObj.star D)
      c) (Chain.word h) = product ((List.ofFn c).extract i j) := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := Fin.le_zero_iff.1 h
    rw [Chain.word_self]
    simp [product]
    rfl
  | succ t ih =>
    obtain rfl | h' := h.eq_or_lt
    · rw [Chain.word_self]
      simp [product]
      rfl
    · rw [Fin.val_succ, extract_ofFn_succ c t (Fin.le_castSucc_iff.2 h')]
      obtain h'' | h'' := (Fin.le_castSucc_iff.2 h').eq_or_lt
      · subst h''
        rw [Chain.word_step]
        simp [product]
        rfl
      · rw [Chain.word_succ h'', product_concat (extract_ofFn_ne_nil c t h'')]
        exact congrArg (· ⊗ c t) (ih h''.le)

/-- The functor at a monotone map `γ` from `[m]` to `[n]` sends `n` objects to the `m` products of
those in the intervals from `γ (s - 1)` to `γ s`. -/
theorem functor_obj (γ : ⦋m⦌ ⟶ ⦋n⦌) (c : Fin n → C.carrier) (s : Fin m) :
    (functor C γ).obj c s =
      product ((List.ofFn c).extract (γ.toOrderHom s.castSucc) (γ.toOrderHom s.succ)) := by
  rw [functor_eq]
  exact liftHom_word c _

/-- The natural isomorphism that the algebra `C` has at two composable monotone maps. -/
noncomputable def comparison (γ : ⦋m⦌ ⟶ ⦋n⦌) (δ : ⦋p⦌ ⟶ ⦋m⦌) :
    functor C γ ⋙ functor C δ ⟶ functor C (δ ≫ γ) :=
  ((Diagram.homEquiv.symm (tensorAlgebra C).toHom).comp
    (ordinalTriangle (toPoint n) γ δ)).hom.natTrans

/-- The comparison of `c₀ ⊗ (c₁ ⊗ c₂)` with the product `(c₀ ⊗ c₁) ⊗ c₂` is the inverse of the
associator. -/
theorem comparison_associator (c : Fin 3 → C.carrier) :
    (comparison C (SimplexCategory.δ 2) (SimplexCategory.δ 1)).app c (0 : Fin 1) ≍
      (α_ (c 0) (c 1) (c 2)).inv :=
  cells_comp_associator (hasRightExactComposition_single C) (toPoint 3) c

/-- The comparison of `(c₀ ⊗ c₁) ⊗ c₂` with itself is the identity. -/
theorem comparison_id (c : Fin 3 → C.carrier) :
    (comparison C (SimplexCategory.δ 1) (SimplexCategory.δ 1)).app c (0 : Fin 1) ≍
      𝟙 ((c 0 ⊗ c 1) ⊗ c 2) :=
  cells_comp_id (hasRightExactComposition_single C) (toPoint 3) c

/-- The comparison of `𝟙 ⊗ c` with `c` is the left unitor. -/
theorem comparison_leftUnitor (c : Fin 1 → C.carrier) :
    (comparison C (SimplexCategory.σ 0) (SimplexCategory.δ 1)).app c (0 : Fin 1) ≍
      (λ_ (c 0)).hom :=
  cells_comp_leftUnitor (hasRightExactComposition_single C) (toPoint 1) c

/-- The comparison of `c ⊗ 𝟙` with `c` is the right unitor. -/
theorem comparison_rightUnitor (c : Fin 1 → C.carrier) :
    (comparison C (SimplexCategory.σ 1) (SimplexCategory.δ 1)).app c (0 : Fin 1) ≍
      (ρ_ (c 0)).hom :=
  cells_comp_rightUnitor (hasRightExactComposition_single C) (toPoint 1) c

end Tensor

/-! ### Bimodule categories -/

section Bimodule

variable {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D)

/-- The value at the ordinal `[1]` with the identity is the family with the only member `M`. -/
theorem obj_id : (Diagram.homEquiv.symm (bimoduleAlgebra M).toHom).obj (ordinalVertex (𝟙 ⦋1⦌)) =
    ⟨1, fun _ => rexOf M.carrier⟩ := by
  refine Sigma.ext rfl (heq_of_eq (funext fun (t : Fin 1) => ?_))
  obtain rfl : t = 0 := Subsingleton.elim _ _
  rfl

/-- The bimodule `M` is restricted at `0` to the algebra `C`, which acts from the left. -/
theorem endpoint_zero : NDelta.overProj (fun _ : Fin 1 => ⦋0⦌) ≫ NDelta.endpoint 0 ≫
    (bimoduleAlgebra M).toHom = (tensorAlgebra C).toHom :=
  endpoint_zero_comp_bimoduleAlgebra M

/-- The bimodule `M` is restricted at `1` to the algebra `D`, which acts from the right. -/
theorem endpoint_one : NDelta.overProj (fun _ : Fin 1 => ⦋0⦌) ≫ NDelta.endpoint 1 ≫
    (bimoduleAlgebra M).toHom = (tensorAlgebra D).toHom :=
  endpoint_one_comp_bimoduleAlgebra M

/-- The families of objects that lie over an ordinal `[n]` with a monotone map `φ` to `[1]`: of `C`
at the steps over `0`, of `M` at the step from `0` to `1`, and of `D` at the steps over `1`. -/
abbrev Family (φ : ⦋n⦌ ⟶ ⦋1⦌) : Type (w + 1) :=
  Str ((![false, true] : Fin 2 → collage M) ∘ φ.toOrderHom)

/-- The functor that the bimodule `M` has at a monotone map over `[1]`. -/
noncomputable def bimoduleFunctor (φ : ⦋n⦌ ⟶ ⦋1⦌) (γ : ⦋m⦌ ⟶ ⦋n⦌) :
    Family M φ ⥤ Family M (γ ≫ φ) :=
  ((Diagram.homEquiv.symm (bimoduleAlgebra M).toHom).map (ordinalEdge φ γ)).functor

/-- The pairs of an object of `C` and an object of `M`, as families over `0, 0, 1`. -/
def leftPair : C.carrier × M.carrier ⥤ Family M (SimplexCategory.σ 0) :=
  Functor.pi' fun t : Fin 2 => match t with
    | 0 => CategoryTheory.Prod.fst C.carrier M.carrier
    | 1 => CategoryTheory.Prod.snd C.carrier M.carrier

/-- The functor at the map from `[1]` to the ends of `[2]`, over `0, 0, 1`. -/
noncomputable def leftFunctor : C.carrier × M.carrier ⥤ M.carrier :=
  leftPair M ⋙ bimoduleFunctor M _ (SimplexCategory.δ 1) ⋙ Pi.eval _ (0 : Fin 1)

/-- The functor at the map from `[1]` to the ends of `[2]`, over `0, 0, 1`, is the left action. -/
theorem bimoduleFunctor_left : leftFunctor M =
    Functor.uncurry.obj (MonoidalLeftAction.curriedAction C.carrier M.carrier) :=
  (congrArg (leftPair M ⋙ ·) (cells_map_two (hasRightExactComposition_collage M) _)).trans
    (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl)

/-- The pairs of an object of `M` and an object of `D`, as families over `0, 1, 1`. -/
def rightPair : M.carrier × D.carrier ⥤ Family M (SimplexCategory.σ 1) :=
  Functor.pi' fun t : Fin 2 => match t with
    | 0 => CategoryTheory.Prod.fst M.carrier D.carrier
    | 1 => CategoryTheory.Prod.snd M.carrier D.carrier

/-- The functor at the map from `[1]` to the ends of `[2]`, over `0, 1, 1`. -/
noncomputable def rightFunctor : M.carrier × D.carrier ⥤ M.carrier :=
  rightPair M ⋙ bimoduleFunctor M _ (SimplexCategory.δ 1) ⋙ Pi.eval _ (0 : Fin 1)

/-- The functor at the map from `[1]` to the ends of `[2]`, over `0, 1, 1`, is the right action. -/
theorem bimoduleFunctor_right : rightFunctor M =
    Functor.uncurry.obj (MonoidalRightAction.curriedAction D.carrier M.carrier).flip :=
  (congrArg (rightPair M ⋙ ·) (cells_map_two (hasRightExactComposition_collage M) _)).trans
    (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl)

/-- The natural isomorphism that the bimodule `M` has at two composable monotone maps over `[1]`. -/
noncomputable def bimoduleComparison (φ : ⦋n⦌ ⟶ ⦋1⦌) (γ : ⦋m⦌ ⟶ ⦋n⦌) (δ : ⦋p⦌ ⟶ ⦋m⦌) :
    bimoduleFunctor M φ γ ⋙ bimoduleFunctor M (γ ≫ φ) δ ⟶ bimoduleFunctor M φ (δ ≫ γ) :=
  ((Diagram.homEquiv.symm (bimoduleAlgebra M).toHom).comp (ordinalTriangle φ γ δ)).hom.natTrans

/-- The objects `x` and `y` of `C` and `m` of `M`, as a family over `0, 0, 0, 1`. -/
def leftTriple (x y : C.carrier) (m : M.carrier) :
    Family M (SimplexCategory.σ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2)) :=
  fun t : Fin 3 => match t with
    | 0 => x
    | 1 => y
    | 2 => m

set_option smartUnfolding false in
/-- The comparison of `x ⊙ₗ (y ⊙ₗ m)` with `(x ⊗ y) ⊙ₗ m` is the inverse of the associator of the
left action. -/
theorem bimoduleComparison_left (x y : C.carrier) (m : M.carrier) :
    (bimoduleComparison M _ (SimplexCategory.δ 2) (SimplexCategory.δ 1)).app (leftTriple M x y m)
      (0 : Fin 1) ≍ (MonoidalLeftAction.actionAssocIso x y m).inv :=
  cells_comp_associator (hasRightExactComposition_collage M) _ (leftTriple M x y m)

/-- The objects `x` of `C`, `m` of `M` and `y` of `D`, as a family over `0, 0, 1, 1`. -/
def middleTriple (x : C.carrier) (m : M.carrier) (y : D.carrier) :
    Family M (SimplexCategory.σ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2)) :=
  fun t : Fin 3 => match t with
    | 0 => x
    | 1 => m
    | 2 => y

set_option smartUnfolding false in
/-- The comparison of `x ⊙ₗ (m ⊙ᵣ y)` with `(x ⊙ₗ m) ⊙ᵣ y` is the inverse of the middle
associator. -/
theorem bimoduleComparison_middle (x : C.carrier) (m : M.carrier) (y : D.carrier) :
    (bimoduleComparison M _ (SimplexCategory.δ 2) (SimplexCategory.δ 1)).app (middleTriple M x m y)
      (0 : Fin 1) ≍ (BimoduleCategory.middleAssocIso x m y).inv :=
  cells_comp_associator (hasRightExactComposition_collage M) _ (middleTriple M x m y)

/-- The objects `m` of `M` and `x` and `y` of `D`, as a family over `0, 1, 1, 1`. -/
def rightTriple (m : M.carrier) (x y : D.carrier) :
    Family M (SimplexCategory.σ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2)) :=
  fun t : Fin 3 => match t with
    | 0 => m
    | 1 => x
    | 2 => y

set_option smartUnfolding false in
/-- The comparison of `m ⊙ᵣ (x ⊗ y)` with `(m ⊙ᵣ x) ⊙ᵣ y` is the associator of the right action. -/
theorem bimoduleComparison_right (m : M.carrier) (x y : D.carrier) :
    (bimoduleComparison M _ (SimplexCategory.δ 2) (SimplexCategory.δ 1)).app (rightTriple M m x y)
      (0 : Fin 1) ≍ (MonoidalRightAction.actionAssocIso m x y).hom :=
  cells_comp_associator (hasRightExactComposition_collage M) _ (rightTriple M m x y)

/-- An object of `M`, as a family over `0, 1`. -/
def single (m : M.carrier) : Family M (𝟙 ⦋1⦌) :=
  fun t : Fin 1 => match t with
    | 0 => m

/-- The comparison of `𝟙 ⊙ₗ m` with `m` is the unitor of the left action. -/
theorem bimoduleComparison_leftUnitor (m : M.carrier) :
    (bimoduleComparison M _ (SimplexCategory.σ 0) (SimplexCategory.δ 1)).app (single M m)
      (0 : Fin 1) ≍ (MonoidalLeftAction.actionUnitIso (C := C.carrier) m).hom :=
  cells_comp_leftUnitor (hasRightExactComposition_collage M) _ (single M m)

/-- The comparison of `m ⊙ᵣ 𝟙` with `m` is the unitor of the right action. -/
theorem bimoduleComparison_rightUnitor (m : M.carrier) :
    (bimoduleComparison M _ (SimplexCategory.σ 1) (SimplexCategory.δ 1)).app (single M m)
      (0 : Fin 1) ≍ (MonoidalRightAction.actionUnitIso (C := D.carrier) m).hom :=
  cells_comp_rightUnitor (hasRightExactComposition_collage M) _ (single M m)

end Bimodule

/-! ### Algebras in the monoidal infinity-category `Rex_k` -/

section Algebras

variable {J : Fin 1 → SimplexCategory}

variable (k) in
/-- The projection of `Rex_k` to the nerve of the category of pointed finite sets is a coCartesian
fibration. -/
theorem isCoCartesianFibration_rexBase : IsCoCartesianFibration (rexBase.{w} k) :=
  (RexOp.isSymmetricMonoidal_rowsProj k (op fun _ => ⦋0⦌)).isCoCartesianFibration.of_isPullback
    (.of_horiz_isIso ⟨(Category.comp_id _).symm⟩)

/-- An algebra of shape `J` in `Rex_k` is a map to `Rex_k` that lies over the cut functor and sends
the inert maps of ordinals to coCartesian edges. -/
theorem exists_toHom_eq_iff {a : NDelta.over.{w + 2} J ⟶ duskinNerve (RexOp.{w} k)} :
    (∃ A : RexAlgebra.{w} k J, A.toHom = a) ↔
      a ≫ rexBase k = NDelta.overProj J ≫ NDelta.cut 1 ∧
        ∀ e, NDelta.IsInertEdge ((NDelta.overProj J).app _ e) →
          IsCoCartesianEdge (rexBase k) (a.app _ e) := by
  have sq := IsPullback.of_hasPullback (rexBase.{w} k) (NDelta.cut 1)
  constructor
  · rintro ⟨⟨_, A, rfl, hA, hA'⟩, rfl⟩
    refine ⟨?_, fun e he => ?_⟩
    · rw [Category.assoc, sq.w, ← Category.assoc, hA]
    · obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
      exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback
        (isCoCartesianFibration_rexBase k) sq _).2
          (hA' _ (isCoCartesianEdge_nerveMap_over_forget_op _ f) he)
  · rintro ⟨h, h'⟩
    refine ⟨⟨a, sq.lift a _ h, sq.lift_fst _ _ _, sq.lift_snd _ _ _, fun e _ he =>
      .of_isPullback sq ?_⟩, rfl⟩
    rw [← NatTrans.comp_app_apply, sq.lift_fst]
    exact h' e he

/-- A constant map to a family of categories that is not empty is no algebra: the ordinal `[0]` has
no step. -/
theorem toHom_ne_const {X : RexOp.{w} k} (hX : X.size ≠ 0) (A : RexAlgebra.{w} k J) :
    A.toHom ≠ SSet.const (cellVertex X) := fun h => by
  have h₀ := (exists_toHom_eq_iff.1 ⟨A, h⟩).1
  let x : (NDelta.over.{w + 2} J) _⦋0⦌ := nerveEquiv.symm
    (op (Over.mk (Y := DeltaN.of fun _ => ⦋0⦌) fun i => SimplexCategory.const _ (J i) 0))
  have h₁ := congrArg (fun φ => FinPtd.card (nerveEquiv (φ.app _ x))) h₀
  exact hX (h₁.trans (numCells_one _))

end Algebras

/-! ### Graded vector spaces -/

section Graded

open FusionFieldTheory Published2.GradedVect

variable {k : Type} [Field k] {G H : Type} [Group G] [Finite G] [Group H] [Finite H]

variable (k) in
/-- The graded vector space of dimension `1` in the degree `g`. -/
abbrev line (g : G) : (gradedVect k G).carrier := VecG.single k _ g

/-- The product of a line with a list of lines is the line of the product of their degrees. -/
theorem nonempty_foldl_iso (l : List G) {x : G} {X : (gradedVect k G).carrier} (e : X ≅ line k x) :
    Nonempty ((l.map (line k)).foldl (fun x y => x ⊗ y) X ≅ line k (x * l.prod)) := by
  induction l generalizing x X with
  | nil => exact ⟨e ≪≫ eqToIso (congrArg (line k) (by simp))⟩
  | cons y l ih =>
    obtain ⟨e'⟩ := ih ((e ⊗ᵢ Iso.refl (line k y)) ≪≫ VecG.singleTensorIso x y)
    exact ⟨e' ≪≫ eqToIso (congrArg (line k) (by simp [mul_assoc]))⟩

/-- The product of a list of lines is the line of the product of their degrees. -/
theorem nonempty_product_iso (l : List G) :
    Nonempty (product (l.map (line k)) ≅ line k l.prod) := by
  cases l with
  | nil => exact ⟨Iso.refl _⟩
  | cons x l => exact nonempty_foldl_iso l (Iso.refl _)

/-- The algebra of graded vector spaces multiplies lines of the degrees `g₁, …, gₙ` as the group
multiplies these degrees. -/
theorem functor_line (γ : ⦋m⦌ ⟶ ⦋n⦌) (g : Fin n → G) (s : Fin m) (a : G) :
    Nonempty ((functor (gradedVect k G) γ).obj (fun t => line k (g t)) s ≅ line k a) ↔
      ((List.ofFn g).extract (γ.toOrderHom s.castSucc) (γ.toOrderHom s.succ)).prod = a := by
  have h : (List.ofFn fun t => line k (g t)).extract (γ.toOrderHom s.castSucc)
      (γ.toOrderHom s.succ) = ((List.ofFn g).extract (γ.toOrderHom s.castSucc)
        (γ.toOrderHom s.succ)).map (line k) := by
    simp [List.extract_eq_drop_take', List.map_drop, List.map_take, List.map_ofFn,
      Function.comp_def]
  rw [functor_obj, h, ← VecG.single_iso_iff (k := k)]
  obtain ⟨e⟩ := nonempty_product_iso (k := k) ((List.ofFn g).extract (γ.toOrderHom s.castSucc)
    (γ.toOrderHom s.succ))
  exact ⟨fun ⟨f⟩ => ⟨e.symm ≪≫ f⟩, fun ⟨f⟩ => ⟨e ≪≫ f⟩⟩

/-- A homomorphism `f` from `H` to `G` makes the graded vector spaces of `G` a bimodule category, in
which the line of degree `h` sends the line of degree `x` to the one of degree `f h * x`. -/
theorem leftFunctor_line (f : H →* G) (h : H) (x a : G) :
    Nonempty ((leftFunctor (pushforwardBimodule k f)).obj (line k h, line k x) ≅ line k a) ↔
      f h * x = a := by
  rw [bimoduleFunctor_left, ← VecG.single_iso_iff (k := k)]
  have e : (Functor.uncurry.obj (MonoidalLeftAction.curriedAction _
      (pushforwardBimodule k f).carrier)).obj (line k h, line k x) ≅ line k (f h * x) :=
    VecG.singleTensorIso (f h) x
  exact ⟨fun ⟨f⟩ => ⟨e.symm ≪≫ f⟩, fun ⟨f⟩ => ⟨e ≪≫ f⟩⟩

/-- In the right action of this bimodule category the line of degree `y` sends the line of degree
`x` to the one of degree `x * y`. -/
theorem rightFunctor_line (f : H →* G) (x y a : G) :
    Nonempty ((rightFunctor (pushforwardBimodule k f)).obj (line k x, line k y) ≅ line k a) ↔
      x * y = a := by
  rw [bimoduleFunctor_right, ← VecG.single_iso_iff (k := k)]
  have e : (Functor.uncurry.obj (MonoidalRightAction.curriedAction _
      (pushforwardBimodule k f).carrier).flip).obj (line k x, line k y) ≅ line k (x * y) :=
    VecG.singleTensorIso x y
  exact ⟨fun ⟨f⟩ => ⟨e.symm ≪≫ f⟩, fun ⟨f⟩ => ⟨e ≪≫ f⟩⟩

end Graded

end TensorAlgebraSanity

end ComparisonTheorems.TCPresentation
