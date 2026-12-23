import Canon.Other.Proofs.Lemmas.Category.Modular.Encircling
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.RowMultilinear
import Canon.Other.Proofs.Lemmas.StateSum.Multilinear

/-!
# The value of the chain mail

Closed by states and dual states on the sides, the row of blocks gives the product of the values of
the tetrahedra. Summed over the colours of the meridians, the caps are the sum over dual bases of
those functionals. So the chain mail, summed over the colours of its meridians, is a multiple of
the simplicial invariant.

## Main definitions

* `Canon.ChainMail.sideFunctional`: states and dual states as functionals on the sides.

## Main results

* `Canon.ChainMail.endScalar_blocks_closeRow`
* `Canon.ChainMail.sum_qdim_mul_eval_word`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ChainMail

open SlicedTangle StateSum

universe v u w w' z t

section Transport

variable {C : Type u} [Category.{v} C]

/-- An equation of an object with itself changes nothing. -/
theorem eqToHom_comp_self {X Y : C} (h : X = X) (f : X ⟶ Y) : eqToHom h ≫ f = f := by simp

/-- An equation and its inverse in the middle of a composite cancel. -/
theorem comp_eqToHom_eqToHom_comp {X A B Y : C} (f : X ⟶ A) (h₁ : A = B) (h₂ : B = A)
    (g : A ⟶ Y) : (f ≫ eqToHom h₁) ≫ eqToHom h₂ ≫ g = f ≫ g := by
  subst h₁; simp

variable [MonoidalCategory C] [RightRigidCategory C] {κ : Type w} (F : κ → C)

/-- A row of four bundles closed by four functionals. -/
theorem closeRow_four {β : Type*} (ends : β → List (TangleEnd κ))
    (φ : ∀ p, endsObject F (ends p) ⟶ 𝟙_ C) {L : List β} {a b c d : β} (h : L = [a, b, c, d]) :
    closeRow F ends φ L = eqToHom (congrArg (endsObject F) (by subst h; simp)) ≫
      closeEnds F (φ a) (closeEnds F (φ b) (closeEnds F (φ c) (φ d))) := by
  subst h
  have h1 : closeEnds F (φ d) (𝟙 (endsObject F [])) =
      eqToHom (congrArg (endsObject F) (List.append_nil (ends d))) ≫ φ d := closeEnds_id F _
  change closeEnds F (φ a) (closeEnds F (φ b) (closeEnds F (φ c)
    (closeEnds F (φ d) (𝟙 (endsObject F []))))) = _
  rw [h1, closeEnds_eqToHom F (List.append_nil (ends d)),
    closeEnds_eqToHom F (congrArg (ends c ++ ·) (List.append_nil (ends d))),
    closeEnds_eqToHom F (congrArg (ends b ++ ·) (congrArg (ends c ++ ·)
      (List.append_nil (ends d))))]

end Transport

section Blocks

variable {k : Type z} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C]
  {κ : Type w} (F : κ → C) {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))
  {V : Type t} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)
  (ec : T.Simplex 1 → κ)

/-- States and dual states of the triangles as functionals on the bundles at the sides. -/
def sideFunctional (x : ∀ s, faceSpace T (fun e => F (ec e)) s)
    (y : ∀ s, dualFaceSpace T (fun e => F (ec e)) s) :
    ∀ p : T.Simplex 2 × Bool, endsObject F (sideEnds T ec p) ⟶ 𝟙_ C
  | (s, true) => functional F (y s)
  | (s, false) => dualFunctional F (x s)

variable (x : ∀ s, faceSpace T (fun e => F (ec e)) s)
  (y : ∀ s, dualFaceSpace T (fun e => F (ec e)) s)

/-- A block closed by states and dual states has the value of its tetrahedron. -/
theorem endScalar_block_closeRow (τ : T.Simplex 3) :
    endScalar k (X := 𝟙_ C) ((block T ec τ).eval F G ≫
      closeRow F (sideEnds T ec) (sideFunctional F T ec x y) (blockSides T τ)) =
      tetrahedronValue k T (fun e => F (ec e)) x y τ := by
  by_cases h : T.sign τ = 1
  · have e : blockSides T τ =
        [(τ.face 2, true), (τ.face 1, false), (τ.face 3, false), (τ.face 0, true)] := by
      simp [blockSides, blockOrder, side, OrientedSingularManifold.inducedSign, h, pow_succ]
    rw [closeRow_four F (sideEnds T ec) _ e, block, dif_pos h, eval_copy, tetrahedronValue,
      if_pos h]
    simp only [eqToHom_refl, Category.id_comp]
    exact (congrArg (endScalar k) (comp_eqToHom_eqToHom_comp _ _ _ _)).trans
      (eval_positiveBlock F G _ _ _ _)
  · have h' : T.sign τ = -1 := (Int.units_eq_one_or _).resolve_left h
    have e : blockSides T τ =
        [(τ.face 2, false), (τ.face 0, false), (τ.face 3, true), (τ.face 1, true)] := by
      simp [blockSides, blockOrder, side, OrientedSingularManifold.inducedSign, h', pow_succ]
    rw [closeRow_four F (sideEnds T ec) _ e, block, dif_neg h, eval_copy, tetrahedronValue,
      if_neg h]
    simp only [eqToHom_refl, Category.id_comp]
    exact (congrArg (endScalar k) (comp_eqToHom_eqToHom_comp _ _ _ _)).trans
      (eval_negativeBlock F G _ _ _ _)

/-- The row of blocks closed by states and dual states has the product of the values of the
tetrahedra. -/
theorem endScalar_blocks_closeRow : ∀ ts : List (T.Simplex 3),
    endScalar k (X := 𝟙_ C) ((blocks T ec ts).eval F G ≫
      closeRow F (sideEnds T ec) (sideFunctional F T ec x y) (ts.flatMap (blockSides T))) =
      (ts.map (tetrahedronValue k T (fun e => F (ec e)) x y)).prod
  | [] => by
    refine (congrArg (endScalar k) (Category.id_comp _)).trans ?_
    exact endScalar_id
  | τ :: ts => by
    have e : closeRow F (sideEnds T ec) (sideFunctional F T ec x y)
        ((τ :: ts).flatMap (blockSides T)) =
      eqToHom (congrArg (endsObject F) List.flatMap_append) ≫
        closeEnds F (closeRow F (sideEnds T ec) (sideFunctional F T ec x y) (blockSides T τ))
          (closeRow F (sideEnds T ec) (sideFunctional F T ec x y)
            (ts.flatMap (blockSides T))) := by
      rw [closeRow_append, eqToHom_trans_assoc]
      exact (eqToHom_comp_self _ _).symm
    rw [blocks, eval_copy, e]
    simp only [eqToHom_refl, Category.id_comp]
    rw [List.map_cons, List.prod_cons, ← endScalar_block_closeRow F G T ec x y τ,
      ← endScalar_blocks_closeRow ts, ← endScalar_comp]
    refine congrArg (endScalar k) ?_
    refine (comp_eqToHom_eqToHom_comp _ _ _ _).trans ?_
    exact eval_tensor_closeEnds F G _ _ _ _

end Blocks

section Modular

variable {k : Type z} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]
  [DecidableEq (SimpleClass C)] {Coupon : List (TangleEnd C) → List (TangleEnd C) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd C)⦄, Coupon s t →
    (endsObject (fun X : C => X) s ⟶ endsObject (fun X : C => X) t))
  {V : Type t} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)
  (ec : T.Simplex 1 → C)

/-- The chain mail, summed over the colours of its meridians, is the dimension to the number of
triangles times the simplicial invariant. -/
theorem sum_qdim_mul_eval_word :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    ∑ g : T.Simplex 2 → SimpleClass C, (∏ s, qdim k (g s).rep) *
        endScalar k (X := 𝟙_ C)
          ((word T ec fun s => (g s).rep : SlicedTangle C Coupon [] []).eval (fun X => X) G) =
      sphericalDim k C ^ Fintype.card (T.Simplex 2) * simplicialInvariant k T ec := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  let I : C → C := fun X => X
  let b := fun s => Module.finBasis k (faceSpace T ec s)
  let S := sphericalDim k C
  let q : ∀ s : T.Simplex 2, SimpleClass C → (endsObject I (sixEnds T ec s) ⟶ 𝟙_ C) :=
    fun s σ => qdim k σ.rep • capValue I G T ec (fun _ => σ.rep) s
  let Q := fun (j : ∀ s, Fin (Module.finrank k (faceSpace T ec s))) =>
    sideFunctional I T ec (fun s => b s (j s)) (fun s => traceDual (b s) (j s))
  let P : ∀ s, Fin (Module.finrank k (faceSpace T ec s)) →
      (endsObject I (sixEnds T ec s) ⟶ 𝟙_ C) := fun s i =>
    closeEnds I (functional I (traceDual (b s) i)) (dualFunctional I (b s i))
  have hone : ∀ s, ∑ σ, q s σ = S • ∑ i, P s i := by
    intro s
    refine Eq.trans ?_ (kirbyLoop_bundleCaps I G (b s))
    simp only [q, capValue, kirbyLoop, padRight, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]
    rfl
  let R := closeRowMultilinear (k := k) I (sixEnds T ec)
  let ι := eqToHom (congrArg (endsObject I) (flatMap_triangleSides T ec Finset.univ.toList))
  have hrow : ι ≫ R (fun s => ∑ σ, q s σ) =
      S ^ Fintype.card (T.Simplex 2) •
        ∑ j : ∀ s, Fin (Module.finrank k (faceSpace T ec s)),
          closeRow I (sideEnds T ec) (Q j) (Finset.univ.toList.flatMap (triangleSides T)) := by
    simp only [hone]
    rw [MultilinearMap.map_smul_univ, MultilinearMap.map_sum, Finset.prod_const,
      Finset.card_univ, Linear.comp_smul, Preadditive.comp_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    refine (congrArg (ι ≫ ·) (closeRow_pairs I (sideEnds T ec) (fun s => (s, true))
      (fun s => (s, false)) (Q j) _)).trans ?_
    exact (eqToHom_trans_assoc _ _ _).trans (eqToHom_comp_self _ _)
  let d₁ : 𝟙_ C ⟶ endsObject I ((blockRow T).flatMap (sideEnds T ec)) :=
    (blocks T ec Finset.univ.toList : SlicedTangle C Coupon [] _).eval I G
  let d₂ : endsObject I ((blockRow T).flatMap (sideEnds T ec)) ⟶ endsObject I
      ((Finset.univ.toList.flatMap (triangleSides T)).flatMap (sideEnds T ec)) := (sortBundles
    (sideEnds T ec) (blockRow T) (capRow T) (blockRow_perm_capRow T) :
      SlicedTangle C Coupon _ _).eval I G
  let W : (T.Simplex 2 → SimpleClass C) → (𝟙_ C ⟶ 𝟙_ C) := fun g =>
    (word T ec fun s => (g s).rep : SlicedTangle C Coupon [] []).eval I G
  have hword : ∀ g : T.Simplex 2 → SimpleClass C, (∏ s, qdim k (g s).rep) • W g =
      d₁ ≫ d₂ ≫ ι ≫ R (fun s => q s (g s)) := by
    intro g
    have e₀ : (caps T ec (fun s => (g s).rep) Finset.univ.toList :
        SlicedTangle C Coupon _ _).eval I G =
          ι ≫ R (fun s => capValue I G T ec (fun _ => (g s).rep) s) :=
      eval_caps I G T ec _ _
    have e : W g = d₁ ≫ d₂ ≫ ι ≫ R (fun s => capValue I G T ec (fun _ => (g s).rep) s) := by
      refine (eval_comp I G _ _).trans ?_
      refine congrArg (d₁ ≫ ·) ((eval_comp I G _ _).trans ?_)
      exact congrArg (d₂ ≫ ·) e₀
    rw [e]
    simp only [q]
    rw [MultilinearMap.map_smul_univ, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul]
  have hsum : ∑ g : T.Simplex 2 → SimpleClass C, (∏ s, qdim k (g s).rep) • W g =
      S ^ Fintype.card (T.Simplex 2) •
        ∑ j, d₁ ≫ closeRow I (sideEnds T ec) (Q j) (blockRow T) := by
    simp only [hword, ← Preadditive.comp_sum]
    rw [← MultilinearMap.map_sum, hrow]
    simp only [Linear.comp_smul, Preadditive.comp_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => congrArg (d₁ ≫ ·) ?_)
    exact eval_sortBundles_comp_closeRow I (sideEnds T ec) (Q j) G _ _ _
  have hscalar := congrArg (endScalar k (X := 𝟙_ C)) hsum
  simp only [endScalar_sum, endScalar_smul] at hscalar
  refine hscalar.trans (congrArg _ ?_)
  rw [simplicialInvariant_eq_sum k T ec b]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (endScalar_blocks_closeRow I G T ec _ _ _).trans ?_
  exact Finset.prod_map_toList _ _

end Modular

end Canon.ChainMail
