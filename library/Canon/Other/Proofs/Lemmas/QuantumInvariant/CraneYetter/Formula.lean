import Canon.Other.Proofs.Lemmas.Category.Modular.DimensionNonzero
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.BlockEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.BlockRow
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.WordColours
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRedirect
import Canon.Other.Proofs.Lemmas.StateSum.CraneYetterNetworks
import Canon.Other.Proofs.QuantumInvariant.RTInvariant

/-!
# The weighted sum of the Crane–Yetter word

Labelled by the triangles and the tetrahedra, the word has as weighted sum over colourings a power
of the dimension times the invariant of Crane, Yetter and Kauffman.

## Main results

* `Canon.CraneYetter.colouringSum_word`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.CraneYetter

open SlicedTangle StateSum

universe v u z t

variable {k : Type z} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]
  [NeZero (sphericalDim k C)]
  {V : Type t} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)
  {m : ℕ} (ec : W.Simplex 2 → Fin m) (dc : W.Simplex 3 → Fin m)

open Classical in
/-- The weighted sum of the word labelled by triangles and tetrahedra is a power of the dimension
times the invariant of Crane, Yetter and Kauffman. -/
theorem colouringSum_word (hb : Function.Bijective (Sum.elim ec dc))
    (hd : (word W ec dc : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).IsComponentLabelled) :
    colouringSum k C (word W ec dc) hd =
      sphericalDim k C ^ ((Fintype.card (W.Simplex 1) : ℤ) + Fintype.card (W.Simplex 3) -
          Fintype.card (W.Simplex 0)) * craneYetterInvariant k C W := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have := simple_unit k (C := C)
  let E := Equiv.ofBijective _ hb
  let Φ : ((W.Simplex 2 → SimpleClass C) × (W.Simplex 3 → SimpleClass C)) ≃
      (Fin m → SimpleClass C) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (E.arrowCongr (Equiv.refl _))
  have hΦ₁ : ∀ j g e, Φ (j, g) (ec e) = j e := fun j g e => by
    have : E.symm (ec e) = Sum.inl e := E.symm_apply_eq.2 rfl
    simp [Φ, Equiv.sumArrowEquivProdArrow, this]
  have hΦ₂ : ∀ j g s, Φ (j, g) (dc s) = g s := fun j g s => by
    have : E.symm (dc s) = Sum.inr s := E.symm_apply_eq.2 rfl
    simp [Φ, Equiv.sumArrowEquivProdArrow, this]
  have key : ∀ j g, (∏ i, qdim k (Φ (j, g) i).rep) *
      endScalar k (X := 𝟙_ C) ((word W ec dc : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).eval
        (fun i => (Φ (j, g) i).rep) (noCouponMap fun i => (Φ (j, g) i).rep)) =
      (∏ e, qdim k (j e).rep) * ((∏ s, qdim k (g s).rep) *
        endScalar k (X := 𝟙_ C) ((word W (fun e => (j e).rep) (fun s => (g s).rep) :
          SlicedTangle C (NoCoupon C) [] []).eval (fun X => X) (noCouponMap fun X => X))) := by
    intro j g
    rw [← mul_assoc]
    refine congrArg₂ (· * ·) ?_ (congrArg (endScalar k (X := 𝟙_ C)) ?_)
    · rw [← Fintype.prod_equiv E (fun x => qdim k (Φ (j, g) (E x)).rep) _ fun x => rfl,
        Fintype.prod_sum_type]
      simp [E, hΦ₁, hΦ₂]
    · refine (eval_colourStrands (fun i => (Φ (j, g) i).rep) (fun X => X) _).symm.trans ?_
      rw [colourStrands_word]
      simp only [Function.comp_def, hΦ₁, hΦ₂]
  let b := fun (j : W.Simplex 2 → SimpleClass C) τ =>
    Module.finBasis k (UpSpace (fun s : SimpleClass C => s.rep) j τ)
  have hS : sphericalDim k C ≠ 0 := sphericalDim_ne_zero_of_isModularCategory
  have hN : familyDimension k (fun s : SimpleClass C => s.rep) = sphericalDim k C := by
    simp only [familyDimension, sphericalDim]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have hCY : craneYetterInvariant k C W =
      craneYetterSum k (fun s : SimpleClass C => s.rep) W
        (fun _ _ _ => Module.finBasis k _) := by
    simp only [craneYetterInvariant, craneYetterSum, colouringWeight, familyDimension]
    congr!
  rw [hCY, craneYetterSum_eq_sum_networkValue (isCompleteSimpleFamily_rep k) _ b, Finset.mul_sum,
    colouringSum]
  refine (Finset.sum_congr (s₂ := (Finset.univ : Finset (Fin m → SimpleClass C))) (by ext; simp)
    fun _ _ => rfl).trans ((Equiv.sum_comp Φ fun f => (∏ i, qdim k (f i).rep) *
      endScalar k (X := 𝟙_ C) ((word W ec dc : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).eval
        (fun i => (f i).rep) (noCouponMap fun i => (f i).rep))).symm.trans ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [key, ← Finset.mul_sum]
  refine (congrArg ((∏ e, qdim k (j e).rep) * ·)
    (sum_qdim_mul_eval_word (k := k) (noCouponMap fun X : C => X) W (fun e => (j e).rep)
      (b j))).trans ?_
  rw [hN, ← mul_assoc (sphericalDim k C ^ _), ← mul_assoc (sphericalDim k C ^ _),
    ← zpow_add₀ hS]
  rw [show ((Fintype.card (W.Simplex 1) : ℤ) + Fintype.card (W.Simplex 3) -
      Fintype.card (W.Simplex 0)) + ((Fintype.card (W.Simplex 0) : ℤ) -
      Fintype.card (W.Simplex 1)) = (Fintype.card (W.Simplex 3) : ℕ) by ring, zpow_natCast]
  have hblocks : ∀ p : ∀ τ, Fin (Module.finrank k
        (UpSpace (fun s : SimpleClass C => s.rep) j τ)),
      endScalar k (X := 𝟙_ C)
        ((blocks W (fun e => (j e).rep) Finset.univ.toList :
            SlicedTangle C (NoCoupon C) [] _).eval (fun X => X) (noCouponMap fun X : C => X) ≫
          ChainMail.closeRow (fun X => X) (sideEnds W fun e => (j e).rep)
            (sideFunctional (fun X => X) W (fun e => (j e).rep) (fun τ => b j τ (p τ))
              (fun τ => traceDual (b j τ) (p τ))) (blockRow W)) =
        ∏ ξ, networkValue k (fun s : SimpleClass C => s.rep) j (fun τ => b j τ (p τ))
          (fun τ => traceDual (b j τ) (p τ)) ξ := fun p => by
    refine (endScalar_blocks_closeRow (fun X => X) _ W _ _ _
      (endScalar_block_closeRow (fun X => X) _ W _ _ _) _).trans ?_
    exact Finset.prod_map_toList _ _
  rw [Finset.sum_congr rfl fun p _ => hblocks p]
  ring

end Canon.CraneYetter
