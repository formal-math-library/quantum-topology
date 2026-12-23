import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.CapEvaluation

/-!
# The value of the Crane–Yetter word for given colours of the triangles

Summed over the colours of the meridians, weighted by their dimensions, the caps are the sum over
dual bases of the functionals on the sides of the tetrahedra. As the crossings of whole bundles do
not see functionals, the word is then the sum over dual bases of the row of blocks closed by them.

## Main results

* `Canon.CraneYetter.sum_qdim_mul_eval_word`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.CraneYetter

open SlicedTangle StateSum
open ChainMail (closeEnds closeRow closeRowMultilinear sortBundles)

universe v u w w' z t

variable {k : Type z} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]
  [DecidableEq (SimpleClass C)] {Coupon : List (TangleEnd C) → List (TangleEnd C) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd C)⦄, Coupon s t →
    (endsObject (fun X : C => X) s ⟶ endsObject (fun X : C => X) t))
  {V : Type t} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)
  (ec : W.Simplex 2 → C)

omit [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] in
/-- The trace dual of the trace dual of a basis is the basis. -/
theorem traceDual_traceDual {X Y : C} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
      Module.Basis κ k (X ⟶ Y)) (i : κ) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    traceDual (traceDual b) i = b i := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  refine (eq_pairingDualBasis _ _ _ _ _ fun l => ?_).symm
  rw [show (if l = i then (1 : k) else 0) = if i = l then 1 else 0 by simp only [eq_comm],
    ← pairing_pairingDualBasis (homTracePairing k X Y) (homTracePairing_flip_bijective k X Y)
      b i l]
  show endScalar k (catTrace (traceDual b l ≫ b i)) = endScalar k (catTrace (b i ≫ traceDual b l))
  rw [catTrace_comp_comm]

open Classical in
/-- The word, summed over the colours of its meridians, is the dimension to the number of
tetrahedra times the sum over dual bases of the row of blocks closed by their functionals. -/
theorem sum_qdim_mul_eval_word {κ : W.Simplex 3 → Type*} [∀ τ, Fintype (κ τ)]
    [∀ τ, DecidableEq (κ τ)]
    (b : haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
      ∀ τ, Module.Basis (κ τ) k (UpSpace (fun X : C => X) ec τ)) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    ∑ g : W.Simplex 3 → SimpleClass C, (∏ τ, qdim k (g τ).rep) *
        endScalar k (X := 𝟙_ C)
          ((word W ec (fun τ => (g τ).rep) : SlicedTangle C Coupon [] []).eval (fun X => X) G) =
      sphericalDim k C ^ Fintype.card (W.Simplex 3) * ∑ p : ∀ τ, κ τ,
        endScalar k (X := 𝟙_ C)
          ((blocks W ec Finset.univ.toList : SlicedTangle C Coupon [] _).eval (fun X => X) G ≫
            closeRow (fun X => X) (sideEnds W ec) (sideFunctional (fun X => X) W ec
              (fun τ => b τ (p τ)) (fun τ => traceDual (b τ) (p τ))) (blockRow W)) := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  let I : C → C := fun X => X
  let S := sphericalDim k C
  let E := pairEnds W ec
  let L := (Finset.univ : Finset (W.Simplex 3)).toList
  let q : ∀ τ : W.Simplex 3, SimpleClass C → (endsObject I (E τ) ⟶ 𝟙_ C) :=
    fun τ σ => qdim k σ.rep • capValue I G W ec (fun _ => σ.rep) τ
  let Q := fun (p : ∀ τ, κ τ) =>
    sideFunctional I W ec (fun τ => b τ (p τ)) (fun τ => traceDual (b τ) (p τ))
  let P : ∀ τ, κ τ → (endsObject I (E τ) ⟶ 𝟙_ C) := fun τ i =>
    closeEnds I (functional I (b τ i)) (functional I (traceDual (b τ) i))
  have hone : ∀ τ, ∑ σ, q τ σ = S • ∑ i, P τ i := by
    intro τ
    have h := kirbyLoop_bundleCaps I G (a := ec (τ.triangle 0 1 3 (by decide)))
      (b := ec (τ.triangle 1 2 3 (by decide))) (c := ec (τ.triangle 0 2 3 (by decide)))
      (d := ec (τ.triangle 0 1 2 (by decide))) (traceDual (b τ))
    simp only [traceDual_traceDual] at h
    refine Eq.trans ?_ h
    simp only [q, capValue, kirbyLoop, padRight, sum_whiskerRight,
      MonoidalLinear.smul_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp,
      Linear.comp_smul, Linear.smul_comp]
    rfl
  have hrow : closeRowMultilinear (k := k) I E (fun τ => ∑ σ, q τ σ) =
      S ^ Fintype.card (W.Simplex 3) •
        ∑ p : ∀ τ, κ τ, eqToHom (congrArg (endsObject I) (flatMap_pairEnds W ec L)) ≫
          closeRow I (sideEnds W ec) (Q p) (L.flatMap (tetrahedronSides W)) := by
    simp only [hone]
    rw [MultilinearMap.map_smul_univ, MultilinearMap.map_sum, Finset.prod_const,
      Finset.card_univ]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    exact ChainMail.closeRow_pairs I (sideEnds W ec) (fun τ => (τ, true)) (fun τ => (τ, false))
      (Q p) L
  let d₁ : 𝟙_ C ⟶ endsObject I ((blockRow W).flatMap (sideEnds W ec)) :=
    (blocks W ec Finset.univ.toList : SlicedTangle C Coupon [] _).eval I G
  let d₂ : endsObject I ((blockRow W).flatMap (sideEnds W ec)) ⟶
      endsObject I ((capRow W).flatMap (sideEnds W ec)) := (sortBundles
    (sideEnds W ec) (blockRow W) (capRow W) (blockRow_perm_capRow W) :
      SlicedTangle C Coupon _ _).eval I G
  let Z : (W.Simplex 3 → SimpleClass C) → (𝟙_ C ⟶ 𝟙_ C) := fun g =>
    (word W ec (fun τ => (g τ).rep) : SlicedTangle C Coupon [] []).eval I G
  have hword : ∀ g : W.Simplex 3 → SimpleClass C, (∏ τ, qdim k (g τ).rep) • Z g =
      d₁ ≫ d₂ ≫ eqToHom (congrArg (endsObject I) (flatMap_pairEnds W ec L).symm) ≫
        closeRowMultilinear (k := k) I E (fun τ => q τ (g τ)) := by
    intro g
    have e : Z g = d₁ ≫ d₂ ≫ eqToHom (congrArg (endsObject I) (flatMap_pairEnds W ec L).symm) ≫
        closeRowMultilinear (k := k) I E
          (fun τ => capValue I G W ec (fun _ => (g τ).rep) τ) := by
      refine (eval_comp I G _ _).trans ?_
      refine congrArg (d₁ ≫ ·) ((eval_comp I G _ _).trans ?_)
      exact congrArg (d₂ ≫ ·) (eval_caps I G W ec _ L)
    rw [e]
    simp only [q]
    rw [MultilinearMap.map_smul_univ, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul]
  have hsum : ∑ g : W.Simplex 3 → SimpleClass C, (∏ τ, qdim k (g τ).rep) • Z g =
      S ^ Fintype.card (W.Simplex 3) •
        ∑ p, d₁ ≫ closeRow I (sideEnds W ec) (Q p) (blockRow W) := by
    simp only [hword, ← Preadditive.comp_sum]
    rw [← MultilinearMap.map_sum, hrow]
    simp only [Linear.comp_smul, Preadditive.comp_sum]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => congrArg (d₁ ≫ ·) ?_)
    refine (congrArg (d₂ ≫ ·) ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _))).trans ?_
    exact ChainMail.eval_sortBundles_comp_closeRow I (sideEnds W ec) (Q p) G _ _ _
  have hscalar := congrArg (endScalar k (X := 𝟙_ C)) hsum
  simp only [endScalar_sum, endScalar_smul] at hscalar
  exact hscalar

end Canon.CraneYetter
