import Canon.Lemmas.ComplementaryLemmas.GradedCoinvariants.ResidualAction
import Canon.Lemmas.PrTensor.Bimodule
import Canon.RepresentationTheory.GeometricLanglands.ArthurInduction
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.OfAdjunction
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace GeometricLanglands.ArthurInductionSanity

universe u

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

section RelativeTensor

variable {k : Type u} [Field k] {𝒱 : Type (u + 1)} [Category.{u} 𝒱] [MonoidalCategory 𝒱]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction 𝒱 M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction 𝒱 N]

/-- A relative tensor product is unique up to a linear equivalence that respects `⊠`. -/
theorem relativeTensorProduct_unique (R R' : RelativeTensorProduct k 𝒱 M N) :
    ∃ (e : R.carrier ≌ R'.carrier) (_ : PrTensor.IsCocontinuousLinear k e.functor),
      ∀ m n, Nonempty (e.functor.obj ((R.functor.functor.obj m).obj n) ≅
        (R'.functor.functor.obj m).obj n) := by
  obtain ⟨e, he, ⟨φ⟩⟩ := R.isUniversal.exists_equivalence R'.isUniversal
  exact ⟨e, he, fun m n => ⟨((TensorCat.BalancedFunctor.functorIso φ).app m).app n⟩⟩

variable [Preadditive 𝒱] [Linear k 𝒱]

/-- The relative tensor product `𝒱 ⊗_𝒱 N = N` with `v ⊠ n = v ⊙ n`. -/
def leftUnitTensor (hN : IsLocallyPresentable.{u} N)
    (h : PrTensor.IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction 𝒱 N)) :
    RelativeTensorProduct k 𝒱 𝒱 N :=
  ⟨N, _, PrTensor.isRelativeDeligneKellyProduct_ofLeftAction hN h⟩

/-- The relative tensor product `M ⊗_𝒱 𝒱 = M` with `m ⊠ v = m ⊙ v`. -/
def rightUnitTensor (hM : IsLocallyPresentable.{u} M)
    (h : PrTensor.IsCocontinuousBilinear k (MonoidalRightAction.curriedAction 𝒱 M)) :
    RelativeTensorProduct k 𝒱 M 𝒱 :=
  ⟨M, _, PrTensor.isRelativeDeligneKellyProduct_ofRightAction hM h⟩

end RelativeTensor

section Residual

variable {k : Type u} [Field k] {𝒱 𝒲 : Type (u + 1)} [Category.{u} 𝒱] [MonoidalCategory 𝒱]
  [Category.{u} 𝒲] [MonoidalCategory 𝒲] {B : Type (u + 1)} [Category.{u} B] [Preadditive B]
  [Linear k B] [MonoidalRightAction 𝒱 B] [MonoidalLeftAction 𝒲 B]
  [TensorCat.BimoduleCategory 𝒲 𝒱 B]
  {S : Type (u + 1)} [Category.{u} S] [Preadditive S] [Linear k S] [MonoidalLeftAction 𝒱 S]
  {R : RelativeTensorProduct k 𝒱 B S}

/-- The residual action `w ⊙ -` of `H_Ǧ` on `ind S`, as an endofunctor. -/
abbrev residualFunctor (Q : QuantizedSymplecticInduction k 𝒱 𝒲 B S R) (w : 𝒲) :
    R.carrier ⥤ R.carrier :=
  letI := Q.action
  { obj x := w ⊙ₗ x
    map f := w ⊴ₗ f }

theorem isCocontinuousLinear_residualFunctor (Q : QuantizedSymplecticInduction k 𝒱 𝒲 B S R)
    (w : 𝒲) : PrTensor.IsCocontinuousLinear k (residualFunctor Q w) :=
  Q.isCocontinuousLinear w

/-- Naturality of `actionIso` in `s`. -/
@[reassoc]
theorem actionIso_naturality_right (Q : QuantizedSymplecticInduction k 𝒱 𝒲 B S R) (w : 𝒲)
    (b : B) {s s' : S} (h : s ⟶ s') :
    (residualFunctor Q w).map ((R.functor.functor.obj b).map h) ≫ (Q.actionIso w b s').hom =
      (Q.actionIso w b s).hom ≫ (R.functor.functor.obj (w ⊙ₗ b)).map h := by
  have h' := Q.actionIso_naturality (𝟙 w) (𝟙 b) h
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHom_id,
    MonoidalLeftAction.id_actionHomLeft] at h'
  exact h'

/-- Naturality of `actionIso` in `b`. -/
@[reassoc]
theorem actionIso_naturality_mid (Q : QuantizedSymplecticInduction k 𝒱 𝒲 B S R) (w : 𝒲)
    {b b' : B} (g : b ⟶ b') (s : S) :
    (residualFunctor Q w).map ((R.functor.functor.map g).app s) ≫ (Q.actionIso w b' s).hom =
      (Q.actionIso w b s).hom ≫ (R.functor.functor.map (w ⊴ₗ g)).app s := by
  have h' := Q.actionIso_naturality (𝟙 w) g (𝟙 s)
  simp only [CategoryTheory.Functor.map_id, Category.comp_id,
    MonoidalLeftAction.id_actionHom] at h'
  exact h'

/-- The comparison `w ⊙ (b ⊠ s) ≅ (w ⊙ b) ⊠ s ≅ w ⊙' (b ⊠ s)` of two residual actions. -/
def compareAction (Q Q' : QuantizedSymplecticInduction k 𝒱 𝒲 B S R) (w : 𝒲) :
    R.functor.postcomp _ (isCocontinuousLinear_residualFunctor Q w).isRightExactLinear ≅
      R.functor.postcomp _ (isCocontinuousLinear_residualFunctor Q' w).isRightExactLinear :=
  TensorCat.BalancedFunctor.isoMk
    (NatIso.ofComponents (fun b => NatIso.ofComponents
      (fun s => Q.actionIso w b s ≪≫ (Q'.actionIso w b s).symm) fun {s s'} h => by
        change (residualFunctor Q w).map ((R.functor.functor.obj b).map h) ≫
            (Q.actionIso w b s').hom ≫ (Q'.actionIso w b s').inv =
          ((Q.actionIso w b s).hom ≫ (Q'.actionIso w b s).inv) ≫
            (residualFunctor Q' w).map ((R.functor.functor.obj b).map h)
        rw [actionIso_naturality_right_assoc Q w b h, Category.assoc]
        congr 1
        rw [Iso.comp_inv_eq, Category.assoc, actionIso_naturality_right Q' w b h,
          Iso.inv_hom_id_assoc]) fun {b b'} g => by
      ext s
      change (residualFunctor Q w).map ((R.functor.functor.map g).app s) ≫
          (Q.actionIso w b' s).hom ≫ (Q'.actionIso w b' s).inv =
        ((Q.actionIso w b s).hom ≫ (Q'.actionIso w b s).inv) ≫
          (residualFunctor Q' w).map ((R.functor.functor.map g).app s)
      rw [actionIso_naturality_mid_assoc Q w g s, Category.assoc]
      congr 1
      rw [Iso.comp_inv_eq, Category.assoc, actionIso_naturality_mid Q' w g s,
        Iso.inv_hom_id_assoc]) fun b v s => by
    change (residualFunctor Q w).map (R.functor.balancing b v s).hom ≫
        (Q.actionIso w b (v ⊙ₗ s)).hom ≫ (Q'.actionIso w b (v ⊙ₗ s)).inv =
      ((Q.actionIso w (b ⊙ᵣ v) s).hom ≫ (Q'.actionIso w (b ⊙ᵣ v) s).inv) ≫
        (residualFunctor Q' w).map (R.functor.balancing b v s).hom
    have h := Q.actionIso_balance w b v s
    have h' := Q'.actionIso_balance w b v s
    rw [reassoc_of% h, Category.assoc]
    congr 1
    rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, h', Iso.inv_hom_id_assoc]

/-- The residual action of `H_Ǧ` on `ind S` is determined by the action on `B`: for any two
quantized symplectic inductions on the same `R` the action functors `w ⊙ -` are isomorphic, by
exactly one isomorphism that is compatible with `w ⊙ (b ⊠ s) ≅ (w ⊙ b) ⊠ s`. -/
theorem residualAction_unique (Q Q' : QuantizedSymplecticInduction k 𝒱 𝒲 B S R) (w : 𝒲) :
    ∃! θ : residualFunctor Q w ≅ residualFunctor Q' w, ∀ b s,
      θ.hom.app ((R.functor.functor.obj b).obj s) =
        (Q.actionIso w b s).hom ≫ (Q'.actionIso w b s).inv := by
  have hR := R.isUniversal.isLocallyPresentable
  have hQ := isCocontinuousLinear_residualFunctor Q w
  have hQ' := isCocontinuousLinear_residualFunctor Q' w
  let φ := compareAction Q Q' w
  obtain ⟨θ, hθ, hθ'⟩ := R.isUniversal.existsUnique_natTrans hQ hQ' φ.hom
  obtain ⟨ζ, hζ, -⟩ := R.isUniversal.existsUnique_natTrans hQ' hQ φ.inv
  refine ⟨⟨θ, ζ, R.isUniversal.natTrans_ext hQ hQ _ _ fun b s => ?_,
    R.isUniversal.natTrans_ext hQ' hQ' _ _ fun b s => ?_⟩, hθ, fun η hη => Iso.ext (hθ' η.hom hη)⟩
  · rw [NatTrans.comp_app, hθ, hζ]
    exact congr_app (congr_app (TensorCat.BalancedFunctor.functorIso φ).hom_inv_id b) s
  · rw [NatTrans.comp_app, hθ, hζ]
    exact congr_app (congr_app (TensorCat.BalancedFunctor.functorIso φ).inv_hom_id b) s

/-- Any two residual actions on the same `R` have isomorphic action functors. -/
theorem nonempty_residualFunctor_iso (Q Q' : QuantizedSymplecticInduction k 𝒱 𝒲 B S R) (w : 𝒲) :
    Nonempty (residualFunctor Q w ≅ residualFunctor Q' w) :=
  ⟨(residualAction_unique Q Q' w).choose⟩

end Residual

section RightUnitInduction

open TensorCat.BimoduleCategory

variable {k : Type u} [Field k] {𝒱 𝒲 : Type (u + 1)} [Category.{u} 𝒱] [MonoidalCategory 𝒱]
  [Preadditive 𝒱] [Linear k 𝒱] [Category.{u} 𝒲] [MonoidalCategory 𝒲] {B : Type (u + 1)}
  [Category.{u} B] [Preadditive B] [Linear k B] [MonoidalRightAction 𝒱 B] [MonoidalLeftAction 𝒲 B]
  [TensorCat.BimoduleCategory 𝒲 𝒱 B]

/-- Quantized symplectic induction of the regular module category `S = 𝒱`: the bimodule category
`B` itself, with its own left action. -/
def rightUnitInduction (hB : IsLocallyPresentable.{u} B)
    (h : PrTensor.IsCocontinuousBilinear k (MonoidalRightAction.curriedAction 𝒱 B))
    (h' : ∀ w : 𝒲, PrTensor.IsCocontinuousLinear k (MonoidalLeftAction.actionLeft B w)) :
    QuantizedSymplecticInduction k 𝒱 𝒲 B 𝒱 (rightUnitTensor hB h) where
  action := inferInstanceAs (MonoidalLeftAction 𝒲 B)
  isCocontinuousLinear := h'
  actionIso w b v := (middleAssocIso w b v).symm
  actionIso_naturality {w w' b b' v v'} f g h := by
    change (f ⊙ₗₘ (g ⊵ᵣ v ≫ b' ⊴ᵣ h)) ≫ (middleAssocIso w' b' v').inv =
      (middleAssocIso w b v).inv ≫ (f ⊙ₗₘ g) ⊵ᵣ v ≫ (w' ⊙ₗ b') ⊴ᵣ h
    rw [← MonoidalRightAction.actionHom_def, ← MonoidalRightAction.actionHom_def,
      Iso.comp_inv_eq, Category.assoc, middleAssocIso_hom_naturality, Iso.inv_hom_id_assoc]
  actionIso_assoc w w' b v := by
    change (αₗ w w' (b ⊙ᵣ v)).hom ≫ w ⊴ₗ (middleAssocIso w' b v).inv ≫
        (middleAssocIso w (w' ⊙ₗ b) v).inv =
      (middleAssocIso (w ⊗ w') b v).inv ≫ (αₗ w w' b).hom ⊵ᵣ v
    rw [Iso.eq_inv_comp, ← reassoc_of% (pentagon_left w w' b v)]
    simp only [MonoidalLeftAction.actionHomRight_hom_inv_assoc, Iso.hom_inv_id,
      Category.comp_id]
  actionIso_unit b v := by
    change (middleAssocIso (𝟙_ 𝒲) b v).inv ≫ (λₗ b).hom ⊵ᵣ v = (λₗ (b ⊙ᵣ v)).hom
    rw [← triangle_left, Iso.inv_hom_id_assoc]
  actionIso_balance w b v v' := by
    change w ⊴ₗ (αᵣ b v v').inv ≫ (middleAssocIso w b (v ⊗ v')).inv =
      (middleAssocIso w (b ⊙ᵣ v) v').inv ≫ (middleAssocIso w b v).inv ⊵ᵣ v' ≫
        (αᵣ (w ⊙ₗ b) v v').inv
    rw [Iso.eq_inv_comp, ← cancel_epi ((middleAssocIso w b v).hom ⊵ᵣ v'),
      ← cancel_epi (αᵣ (w ⊙ₗ b) v v').hom, ← reassoc_of% (pentagon_right w b v v')]
    simp only [MonoidalLeftAction.actionHomRight_hom_inv_assoc, Iso.hom_inv_id,
      MonoidalRightAction.hom_inv_actionHomLeft_assoc]

end RightUnitInduction

section Graded

open ComplementaryLemmas.GradedCoinvariants

attribute [local instance] rightAction leftAction bimoduleCategory

variable (k : Type u) [Field k] (A : Type) [Group A]

/-- Quantized symplectic induction of the category of vector spaces, on which the representations of
a group `A` act through their underlying spaces, to a category with an action of vector spaces: the
vector spaces graded by `A`. -/
noncomputable def gradedInduction :
    QuantizedSymplecticInduction k (Action (ModuleCat.{u} k) A) (ModuleCat.{u} k) (ModuleCat.{u} k)
      (ModuleCat.{u} k) (relativeProduct k A) where
  action := degreewiseAction k A
  isCocontinuousLinear := (isCocontinuousBilinear_degreewiseAction k A).1
  actionIso := residualIso
  actionIso_naturality := residualIso_naturality
  actionIso_assoc := residualIso_assoc
  actionIso_unit := residualIso_unit
  actionIso_balance := residualIso_balancing

/-- The induced category contains objects that are not of the form `b ⊠ s`, for example a line in
one degree if `A` has more than one element. -/
theorem isEmpty_gradedInduction_line [Nontrivial A] (b s : ModuleCat.{u} k) :
    IsEmpty (((relativeProduct k A).functor.functor.obj b).obj s ≅
      (PrTensorLemmas.familySingle (1 : A)).obj (𝟙_ (ModuleCat.{u} k))) :=
  isEmpty_iso_line k A b s

end Graded

section TrivialSubgroup

open ComplementaryLemmas.GradedCoinvariants

attribute [local instance] leftAction

variable (k : Type u) [Field k] (G : Type) [Group G]

/-- Vector spaces as a bimodule category: the representations of a group `G` act from the left
through their underlying spaces, and vector spaces act from the right. -/
@[instance_reducible]
def fibreBimodule : TensorCat.BimoduleCategory (Action (ModuleCat.{u} k) G) (ModuleCat.{u} k)
    (ModuleCat.{u} k) where
  middleAssocIso W V M := α_ W.V V M
  middleAssocIso_hom_naturality f g h := associator_naturality f.hom g h
  pentagon_left W W' V M := pentagon W.V W'.V V M
  pentagon_right W V M M' := by
    change (α_ W.V V (M ⊗ M')).hom ≫ W.V ◁ (α_ V M M').inv =
      (α_ (W.V ⊗ V) M M').inv ≫ (α_ W.V V M).hom ▷ M' ≫ (α_ W.V (V ⊗ M) M').hom
    simp
  triangle_left V M := by
    change (α_ (𝟙_ _) V M).hom ≫ (λ_ (V ⊗ M)).hom = (λ_ V).hom ▷ M
    simp
  triangle_right W V := by
    change (α_ W.V V (𝟙_ _)).hom ≫ W.V ◁ (ρ_ V).hom = (ρ_ (W.V ⊗ V)).hom
    simp

attribute [local instance] fibreBimodule

/-- Quantized symplectic induction from the trivial subgroup of `G`: vector spaces, on which the
representations of `G` act through their underlying spaces. -/
noncomputable def trivialInduction :
    QuantizedSymplecticInduction k (ModuleCat.{u} k) (Action (ModuleCat.{u} k) G) (ModuleCat.{u} k)
      (ModuleCat.{u} k) (rightUnitTensor (PrTensorLemmas.isLocallyPresentable_moduleCat k)
        ⟨(isCocontinuousBilinear_tensor k).2, (isCocontinuousBilinear_tensor k).1⟩) :=
  rightUnitInduction _ _ fun W => (isCocontinuousBilinear_tensor k).1 W.V

end TrivialSubgroup

/-- The conjugation representation of `SL₂(ℚ)` on `M₂(ℚ)` (the adjoint action). -/
def conjRep :
    Representation ℚ (Matrix.SpecialLinearGroup (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ) where
  toFun g := LinearMap.mulLeft ℚ (g : Matrix (Fin 2) (Fin 2) ℚ) ∘ₗ
    LinearMap.mulRight ℚ ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)
  map_one' := by
    refine LinearMap.ext fun X => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, inv_one,
      Matrix.SpecialLinearGroup.coe_one, one_mul, mul_one, Module.End.one_apply]
  map_mul' g h := by
    refine LinearMap.ext fun X => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Module.End.mul_apply, mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, mul_assoc]

/-- The principal `SL₂ = SL₂` (trivial `Ȟ`) is an even Arthur `SL₂`. -/
theorem principal_even : ∃ φ : EvenArthurSL2 Unit conjRep, φ.toMonoidHom = MonoidHom.snd Unit _ :=
  ⟨⟨MonoidHom.snd Unit _, by
    refine LinearMap.ext fun X => ?_
    have hmul : ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *
        (((-1 : Matrix.SpecialLinearGroup (Fin 2) ℚ)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
          Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    show ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *
      (X * (((-1 : Matrix.SpecialLinearGroup (Fin 2) ℚ)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ)) = X
    rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one] at hmul ⊢
    rw [neg_one_mul] at hmul ⊢
    rw [← mul_neg, hmul, mul_one]⟩, rfl⟩

/-- The standard representation of `SL₂(ℚ)` on `ℚ²`. -/
def stdRep : Representation ℚ (Matrix.SpecialLinearGroup (Fin 2) ℚ) (Fin 2 → ℚ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)).toRingEquiv
    |>.toMonoidHom.comp Matrix.SpecialLinearGroup.coeMonoidHom

/-- The principal `SL₂` is not even for the standard representation: `-1` acts by `-1` on `ℚ²`. -/
theorem snd_not_even_std :
    ¬ ∃ φ : EvenArthurSL2 Unit stdRep, φ.toMonoidHom = MonoidHom.snd Unit _ := by
  rintro ⟨φ, hφ⟩
  have h := φ.even
  rw [hφ] at h
  have h0 := congr_fun (LinearMap.congr_fun h (Pi.single 0 1)) 0
  norm_num [stdRep, Matrix.SpecialLinearGroup.coe_neg] at h0

/-- The block embedding `A ↦ diag(A, 1)` of `2 × 2` into `3 × 3` matrices, `3 = 2 + 1`. -/
def blockEmbedding : Matrix (Fin 2) (Fin 2) ℚ →* Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℚ where
  toFun A := Matrix.fromBlocks A 0 0 1
  map_one' := Matrix.fromBlocks_one
  map_mul' A B := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]

/-- The homomorphism `SL₂(ℚ) → GL₃(ℚ)`, `g ↦ diag(g, 1)`. -/
def slToGL3 : Matrix.SpecialLinearGroup (Fin 2) ℚ →* GL (Fin 2 ⊕ Fin 1) ℚ :=
  (Units.map blockEmbedding).comp Matrix.SpecialLinearGroup.toGL

/-- The adjoint (conjugation) representation of `GL₃(ℚ)` on `M₃(ℚ)`. -/
def conjRepGL3 : Representation ℚ (GL (Fin 2 ⊕ Fin 1) ℚ)
    (Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℚ) where
  toFun g := LinearMap.mulLeft ℚ (g : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℚ) ∘ₗ
    LinearMap.mulRight ℚ ((g⁻¹ : GL (Fin 2 ⊕ Fin 1) ℚ) : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℚ)
  map_one' := by
    refine LinearMap.ext fun X => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, inv_one,
      Units.val_one, one_mul, mul_one, Module.End.one_apply]
  map_mul' g h := by
    refine LinearMap.ext fun X => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Module.End.mul_apply, mul_inv_rev, Units.val_mul, mul_assoc]

/-- `g ↦ diag(g, 1)` is not an even Arthur `SL₂` for the adjoint action of `GL₃(ℚ)`: the image
`diag(-1, -1, 1)` of `-1` is not central, and conjugation by it negates the matrix unit `E₁₃`. -/
theorem slToGL3_not_even :
    ¬ ∃ φ : EvenArthurSL2 Unit conjRepGL3, φ.toMonoidHom = slToGL3.comp (MonoidHom.snd Unit _) := by
  rintro ⟨φ, hφ⟩
  have h := φ.even
  rw [hφ] at h
  have hg : ((slToGL3 (-1) : GL (Fin 2 ⊕ Fin 1) ℚ) : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℚ) =
      Matrix.fromBlocks (-1) 0 0 1 := by
    show Matrix.fromBlocks (((-1 : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
      Matrix (Fin 2) (Fin 2) ℚ)) 0 0 1 = _
    rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
  have hgi : (((slToGL3 (-1))⁻¹ : GL (Fin 2 ⊕ Fin 1) ℚ) :
      Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℚ) = Matrix.fromBlocks (-1) 0 0 1 := by
    rw [← map_inv, inv_neg_one]; exact hg
  have h0 := LinearMap.congr_fun h (Matrix.fromBlocks 0 (Matrix.single (0 : Fin 2) (0 : Fin 1)
    (1 : ℚ)) 0 0 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℚ)
  change ((slToGL3 (-1) : GL (Fin 2 ⊕ Fin 1) ℚ) : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℚ) *
      (Matrix.fromBlocks 0 (Matrix.single (0 : Fin 2) (0 : Fin 1) (1 : ℚ)) 0 0 *
        (((slToGL3 (-1))⁻¹ : GL (Fin 2 ⊕ Fin 1) ℚ) : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℚ)) =
      Matrix.fromBlocks 0 (Matrix.single (0 : Fin 2) (0 : Fin 1) (1 : ℚ)) 0 0 at h0
  rw [hg, hgi, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    at h0
  have h2 := congrFun (congrFun h0.2.1 0) 0
  simp only [Matrix.mul_zero, Fin.isValue, Matrix.mul_one, zero_add, Matrix.neg_mul,
    Matrix.one_mul, mul_one, add_zero, Matrix.add_apply, Matrix.neg_apply,
    Matrix.single_apply_same, Matrix.zero_apply] at h2
  norm_num at h2

/-- With `u^* = 𝟭`, `q-Hitch ≅ Loc ∘ L^{Op}`. -/
theorem quantizedHitchin_of_id {C K D : Type*} [Category C] [Category K] [Category D] (L : C ⥤ K)
    (Loc : K ⥤ D) (q : QuantizedHitchinMap (𝟭 C) L Loc) : Nonempty (q.toFunctor ≅ L ⋙ Loc) :=
  ⟨(Functor.leftUnitor _).symm ≪≫ q.factorization⟩

/-- With `u^* = 𝟭`, a `q-Hitch` exists (`L ⋙ Loc`). -/
theorem quantizedHitchin_exists_of_id {C K D : Type*} [Category C] [Category K] [Category D]
    (L : C ⥤ K) (Loc : K ⥤ D) : Nonempty (QuantizedHitchinMap (𝟭 C) L Loc) :=
  ⟨⟨L ⋙ Loc, Functor.leftUnitor _⟩⟩

/-- Not printed in the source (Theorem 10.3.4(a), printed and pdf page 85, says only
⸢canonically factors as⸣): when `uStar` is a localization, `q-Hitch` is unique up to
isomorphism. -/
theorem quantizedHitchinMap_unique {OpLoc OpGlob KL DBun : Type*} [Category OpLoc]
    [Category OpGlob] [Category KL] [Category DBun] {uStar : OpLoc ⥤ OpGlob} {L : OpLoc ⥤ KL}
    {Loc : KL ⥤ DBun} (W : MorphismProperty OpLoc) [uStar.IsLocalization W]
    (q q' : QuantizedHitchinMap uStar L Loc) : Nonempty (q.toFunctor ≅ q'.toFunctor) :=
  ⟨(Localization.whiskeringLeftFunctor' uStar W DBun).preimageIso (X := q.toFunctor)
    (Y := q'.toFunctor) (q.factorization ≪≫ q'.factorization.symm)⟩

/-- No `q-Hitch` exists when `u^*` identifies two objects that `Loc ∘ L` keeps apart. -/
theorem quantizedHitchinMap_isEmpty :
    IsEmpty (QuantizedHitchinMap ((Functor.const (Discrete Bool)).obj (⟨⟨⟩⟩ : Discrete PUnit.{1}))
      (𝟭 (Discrete Bool)) (𝟭 (Discrete Bool))) :=
  ⟨fun q => by
    have e := (q.factorization.app ⟨true⟩).symm ≪≫ q.factorization.app ⟨false⟩
    have h := Discrete.eq_of_hom e.hom
    simp only [Functor.comp_obj, Functor.id_obj, Bool.true_eq_false] at h⟩

/-- `ℚ → ℚ[X] → ℚ[X]`, `p ↦ p(0)` as a constant. -/
noncomputable abbrev evalZeroConst : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.C.comp (Polynomial.evalRingHom 0)

/-- `ℚ[X] → ℚ[X]`, `p ↦ p(1)` as a constant. -/
noncomputable abbrev evalOneConst : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.C.comp (Polynomial.evalRingHom 1)

theorem evalOneConst_comp_evalZeroConst : evalZeroConst = evalOneConst.comp evalZeroConst := by
  ext p <;> simp only [RingHom.coe_comp, Polynomial.coe_evalRingHom, Function.comp_apply,
    Polynomial.eval_C, Polynomial.eval_X, map_zero, Polynomial.coeff_zero, Polynomial.eval_zero]

/-- An affine `q-Hitch`: quasi-coherent sheaves on affine schemes are modules and pushforward is
restriction of scalars. `u^*` is modelled by the pushforward along `𝔸¹ → Spec ℚ` (the source's
is a pullback; this one is no localization, so `quantizedHitchinMap_unique` does not apply here;
and `L ⋙ Loc ≅ Loc`), `L` along the constant map `𝔸¹ → 𝔸¹` at `1`, `Loc` along the constant
map at `0`, and `q-Hitch : ℚ-Mod → ℚ[X]-Mod` the pushforward along the point `0 : Spec ℚ → 𝔸¹`
(skyscraper modules). -/
noncomputable def pointQHitch :
    QuantizedHitchinMap (ModuleCat.restrictScalars.{0} (Polynomial.C : ℚ →+* Polynomial ℚ))
      (ModuleCat.restrictScalars.{0} evalOneConst)
      (ModuleCat.restrictScalars.{0} evalZeroConst) where
  toFunctor := ModuleCat.restrictScalars (Polynomial.evalRingHom (0 : ℚ))
  factorization := (ModuleCat.restrictScalarsComp' (Polynomial.evalRingHom 0) Polynomial.C
      evalZeroConst rfl).symm ≪≫
    ModuleCat.restrictScalarsComp' evalZeroConst evalOneConst evalZeroConst
      evalOneConst_comp_evalZeroConst

/-- The `q-Hitch` of `pointQHitch` is not an equivalence: `ℚ[X]` is not a skyscraper module. -/
theorem pointQHitch_not_isEquivalence : ¬ pointQHitch.toFunctor.IsEquivalence := by
  intro hq
  let M := ModuleCat.of (Polynomial ℚ) (Polynomial ℚ)
  let e := pointQHitch.toFunctor.objObjPreimageIso M
  have hX : e.inv.hom ((Polynomial.X : Polynomial ℚ) • (1 : Polynomial ℚ)) = 0 := by
    rw [map_smul]
    erw [ModuleCat.restrictScalars.smul_def]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X]
    exact zero_smul ℚ (show pointQHitch.toFunctor.objPreimage M from e.inv.hom 1)
  have := congrArg e.hom.hom hX
  rw [← ModuleCat.comp_apply, e.inv_hom_id, ModuleCat.id_apply, map_zero, smul_eq_mul,
    mul_one] at this
  exact Polynomial.X_ne_zero this

/-- Restriction of scalars along `p ↦ p(0)`, from `ℚ`-modules to `ℚ[X]`-modules, is full: a
`ℚ[X]`-linear map between skyscraper modules is `ℚ`-linear. -/
theorem restrictEvalZero_full :
    (ModuleCat.restrictScalars.{0} (Polynomial.evalRingHom (0 : ℚ))).Full :=
  ⟨fun {M N} g => ⟨ModuleCat.ofHom
    { toFun := g.hom
      map_add' := g.hom.map_add
      map_smul' := fun c m => by
        have h := g.hom.map_smul (Polynomial.C c) m
        rw [ModuleCat.restrictScalars.smul_def] at h
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, RingHom.id_apply] at h ⊢
        convert h using 2
        erw [ModuleCat.restrictScalars.smul_def]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C]
        exact Iff.rfl },
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)⟩⟩

/-- The morphisms of `ℚ[X]`-modules inverted by the pullback `M ↦ ℚ ⊗_{ℚ[X]} M = M / XM` to the
point `0` of `𝔸¹`. -/
noncomputable abbrev evalZeroIsos : MorphismProperty (ModuleCat.{0} (Polynomial ℚ)) :=
  (MorphismProperty.isomorphisms _).inverseImage
    (ModuleCat.extendScalars.{0, 0, 0} (Polynomial.evalRingHom (0 : ℚ)))

/-- A `q-Hitch` whose `u^*` is a pullback, as in the source: `u^*` is the pullback
`M ↦ M / XM` along the point `0 : Spec ℚ → 𝔸¹` (`ModuleCat.extendScalars`), `q-Hitch` the
pushforward along the same point, `L = 𝟭` and `Loc = u^* ⋙ q-Hitch` (the factorization holds by
definition). -/
noncomputable def pullbackQHitch :
    QuantizedHitchinMap (ModuleCat.extendScalars.{0, 0, 0} (Polynomial.evalRingHom (0 : ℚ)))
      (𝟭 (ModuleCat.{0} (Polynomial ℚ)))
      (ModuleCat.extendScalars.{0, 0, 0} (Polynomial.evalRingHom (0 : ℚ)) ⋙
        ModuleCat.restrictScalars.{0} (Polynomial.evalRingHom (0 : ℚ))) where
  toFunctor := ModuleCat.restrictScalars.{0} (Polynomial.evalRingHom (0 : ℚ))
  factorization := (Functor.leftUnitor _).symm

/-- The `u^*` of `pullbackQHitch` is a localization (the left adjoint of the fully faithful
`restrictScalars`), so `quantizedHitchinMap_unique` applies at the model: every `q-Hitch` with
these data is isomorphic to `pullbackQHitch`. The statement holds of any term of this type in
place of `pullbackQHitch`. -/
theorem pullbackQHitch_unique
    (q : QuantizedHitchinMap (ModuleCat.extendScalars.{0, 0, 0} (Polynomial.evalRingHom (0 : ℚ)))
      (𝟭 (ModuleCat.{0} (Polynomial ℚ)))
      (ModuleCat.extendScalars.{0, 0, 0} (Polynomial.evalRingHom (0 : ℚ)) ⋙
        ModuleCat.restrictScalars.{0} (Polynomial.evalRingHom (0 : ℚ)))) :
    Nonempty (q.toFunctor ≅ pullbackQHitch.toFunctor) :=
  haveI := restrictEvalZero_full
  haveI : (ModuleCat.extendScalars.{0, 0, 0} (Polynomial.evalRingHom (0 : ℚ))).IsLocalization
      evalZeroIsos :=
    (ModuleCat.extendRestrictScalarsAdj
      (Polynomial.evalRingHom (0 : ℚ))).isLocalization_leftAdjoint'
  quantizedHitchinMap_unique evalZeroIsos q pullbackQHitch

/-- The free model `IC_n = [n]` in `Discrete (FreeMonoid ℕ)`. -/
abbrev icFree (n : ℕ) : Discrete (FreeMonoid ℕ) := ⟨FreeMonoid.of n⟩

/-- Convolution keeps the order of the factors: `IC_0 ⋆ IC_1 = [0, 1]`. -/
theorem convolutionProduct_free : (convolutionProduct icFree [0, 1]).as =
    FreeMonoid.of 0 * FreeMonoid.of 1 :=
  rfl

/-- In the free model `V_{(1,2)}^3 = 0`: not `Hom(IC_3, IC_{|µ•|})`. -/
theorem multiplicitySpace_free_empty : IsEmpty (multiplicitySpace icFree [1, 2] 3) :=
  ⟨fun f => by
    have h := congrArg FreeMonoid.toList (Discrete.eq_of_hom f)
    simp only [FreeMonoid.toList_of, convolutionProduct, List.map_cons, List.map_nil,
      List.foldr_cons, List.foldr_nil, Discrete.monoidal_tensorObj_as,
      Discrete.monoidal_tensorUnit_as, mul_one, FreeMonoid.toList_mul, List.cons_append,
      List.nil_append, List.cons.injEq, OfNat.ofNat_ne_one, List.ne_cons_self, and_self] at h⟩

/-- The torus `Ǧ = 𝔾_m`: `IC_µ` the skyscraper at `µ ∈ ℤ`. -/
abbrev icTorus (μ : ℤ) : Discrete (Multiplicative ℤ) := ⟨Multiplicative.ofAdd μ⟩

/-- For the torus, `IC_{µ₁} ⋆ ⋯ ⋆ IC_{µₙ} = IC_{|µ•|}`. -/
theorem convolutionProduct_torus (μs : List ℤ) :
    (convolutionProduct icTorus μs).as = Multiplicative.ofAdd μs.sum := by
  induction μs with
  | nil => rfl
  | cons a l ih =>
    show (icTorus a).as * (convolutionProduct icTorus l).as = _
    rw [ih, List.sum_cons, ofAdd_add]

/-- For the torus, `V_{µ•}^λ ≠ 0` iff `λ = |µ•|`. -/
theorem multiplicitySpace_torus (μs : List ℤ) (ν : ℤ) :
    Nonempty (multiplicitySpace icTorus μs ν) ↔ ν = μs.sum := by
  constructor
  · rintro ⟨f⟩
    have h := Discrete.eq_of_hom f
    rw [convolutionProduct_torus] at h
    exact Multiplicative.ofAdd.injective h
  · intro h
    exact ⟨Discrete.eqToHom (by rw [convolutionProduct_torus, h])⟩

section Affine

variable {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]
  (Q : AffineSubspace k P) [Nonempty Q]

/-- `c(ν + ∇) = ν + c(∇)`. -/
theorem quotientProj_vadd (v : V) (p : P) :
    Q.quotientProj (v +ᵥ p) = Submodule.Quotient.mk v + Q.quotientProj p := by
  simp only [AffineSubspace.quotientProj, vadd_vsub_assoc, Submodule.Quotient.mk_add]

/-- `c⁻¹(0) = Conn(F_B)`. -/
theorem quotientProj_eq_zero_iff (p : P) : Q.quotientProj p = 0 ↔ p ∈ Q := by
  rw [AffineSubspace.quotientProj, Submodule.Quotient.mk_eq_zero,
    AffineSubspace.vsub_right_mem_direction_iff_mem (Classical.arbitrary Q).2]

/-- `c(∇) = ∇ - ∇₀ mod 𝔟` for every `∇₀ ∈ Conn(F_B)`. -/
theorem quotientProj_eq_of_mem {q : P} (hq : q ∈ Q) (p : P) :
    Q.quotientProj p = Submodule.Quotient.mk (p -ᵥ q) := by
  rw [AffineSubspace.quotientProj, Submodule.Quotient.eq, vsub_sub_vsub_cancel_left]
  exact AffineSubspace.vsub_mem_direction hq (Classical.arbitrary Q).2

end Affine

section HomScheme

open scoped TensorProduct

variable {R O₁ O₂ : Type u} [CommRing R] [CommRing O₁] [CommRing O₂] [HopfAlgebra R O₁]
  [HopfAlgebra R O₂]

/-- With `W₁ = 0` and `1 ∈ W₂` there are no compatible homomorphisms. -/
theorem compatibleHoms_bot (W₂ : Submodule R O₂) (h1 : (1 : O₂) ∈ W₂) (A : Type u) [CommRing A]
    [Algebra R A] [Nontrivial (A ⊗[R] O₁)] : HopfAlgebra.compatibleHoms O₁ O₂ ⊥ W₂ A = ∅ := by
  ext θ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hθ
  have h := hθ 1 h1
  rw [← Algebra.TensorProduct.one_def, map_one] at h
  simp only [Submodule.bot_coe, Set.image_singleton, TensorProduct.tmul_zero,
    Submodule.span_zero_singleton, Submodule.mem_bot, one_ne_zero] at h

/-- The identity of `G` is `W`-compatible when `W₂ ⊆ W₁`. -/
theorem id_mem_compatibleHoms {W₁ W₂ : Submodule R O₁} (hW : W₂ ≤ W₁) (A : Type u) [CommRing A]
    [Algebra R A] : BialgHom.id A (A ⊗[R] O₁) ∈ HopfAlgebra.compatibleHoms O₁ O₁ W₁ W₂ A :=
  fun w hw => Submodule.subset_span ⟨w, hW hw, rfl⟩

open AlgebraicGeometry in
/-- With `W₁ = 0`, `1 ∈ W₂`, the scheme `Y` has no `A`-points. -/
theorem compatibleHomScheme_no_points (W₂ : Submodule R O₂) (h1 : (1 : O₂) ∈ W₂)
    (Y : HopfAlgebra.CompatibleHomScheme (⊥ : Submodule R O₁) W₂) (A : Type u) [CommRing A]
    [Algebra R A] [Nontrivial (A ⊗[R] O₁)] :
    IsEmpty (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ Y.scheme) :=
  ⟨fun y => by
    simpa only [compatibleHoms_bot W₂ h1 A, Set.mem_empty_iff_false] using (Y.equiv A y).2⟩

open AlgebraicGeometry in
/-- With `W₂ ⊆ W₁`, the identity of `G` is an `A`-point of `Y`: `Y(A)` is not empty. -/
theorem compatibleHomScheme_exists_id_point {W₁ W₂ : Submodule R O₁} (hW : W₂ ≤ W₁)
    (Y : HopfAlgebra.CompatibleHomScheme W₁ W₂) (A : Type u) [CommRing A] [Algebra R A] :
    ∃ y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))) ⟶ Y.scheme,
      (Y.equiv A y).1 = BialgHom.id A (A ⊗[R] O₁) :=
  ⟨(Y.equiv A).symm ⟨_, id_mem_compatibleHoms hW A⟩, by rw [Equiv.apply_symm_apply]⟩

/-- `𝒪(𝔾_m) = ℚ[ℤ]`. -/
abbrev OGm := AddMonoidAlgebra ℚ ℤ

/-- The lattice `W = span{1, X, X⁻¹} ⊆ 𝒪(𝔾_m)`. -/
noncomputable abbrev gmLattice : Submodule ℚ OGm :=
  Submodule.span ℚ {AddMonoidAlgebra.single 0 1, AddMonoidAlgebra.single 1 1,
    AddMonoidAlgebra.single (-1) 1}

/-- The lattice condition excludes the squaring map `𝔾_m → 𝔾_m` (comorphism `X ↦ X²`): no
`W`-compatible homomorphism sends `X` to `X²`. -/
theorem sq_not_mem_compatibleHoms :
    ∀ θ ∈ HopfAlgebra.compatibleHoms OGm OGm gmLattice gmLattice ℚ,
      θ (1 ⊗ₜ AddMonoidAlgebra.single 1 1) ≠ 1 ⊗ₜ AddMonoidAlgebra.single 2 1 := by
  intro θ hθ h
  have hW : ∀ w ∈ gmLattice, w.coeff 2 = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl <;>
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] <;>
        simp only [OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Int.reduceNeg, reduceCtorEq,
          ↓reduceIte]
    | zero => rfl
    | add x y _ _ hx hy =>
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hx, smul_zero]
  have key : ∀ x ∈ Submodule.span ℚ ((fun x : OGm => (1 : ℚ) ⊗ₜ[ℚ] x) '' gmLattice),
      (TensorProduct.lid ℚ OGm x).coeff 2 = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      rw [TensorProduct.lid_tmul, one_smul]
      exact hW w hw
    | zero => rw [map_zero]; rfl
    | add x y _ _ hx hy =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, add_zero]
    | smul a x _ hx =>
      rw [map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hx, smul_zero]
  have hmem := hθ (AddMonoidAlgebra.single 1 1) (Submodule.subset_span (by
    simp only [LaurentPolynomial.single_eq_C_mul_T, map_one, LaurentPolynomial.T_zero, mul_one,
      one_mul, Int.reduceNeg, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]))
  rw [h] at hmem
  have := key _ hmem
  rw [TensorProduct.lid_tmul, one_smul, AddMonoidAlgebra.coeff_single] at this
  simp only [Finsupp.single_eq_same, one_ne_zero] at this

end HomScheme

section TypeAB

variable {k O₁ O₂ : Type*} [Field k] [CommRing O₁] [CommRing O₂] [HopfAlgebra k O₁]
  [HopfAlgebra k O₂]

/-- An isomorphism of group schemes is of type A and of type B. -/
theorem isTypeA_and_isTypeB_of_bijective (φ : O₂ →ₐc[k] O₁) (hφ : Function.Bijective φ) :
    φ.IsTypeA ∧ φ.IsTypeB := by
  refine ⟨hφ.2, ?_⟩
  unfold BialgHom.IsTypeB
  refine ⟨hφ.1, ?_⟩
  have hε : ∀ x, Bialgebra.counitAlgHom k O₁ (φ x) = Bialgebra.counitAlgHom k O₂ x := fun x => by
    simp only [Bialgebra.counitAlgHom_apply, CoalgHomClass.counit_comp_apply]
  have hker : Ideal.comap φ (RingHom.ker (Bialgebra.counitAlgHom k O₁)) =
      RingHom.ker (Bialgebra.counitAlgHom k O₂) := by
    ext x; simp only [Ideal.mem_comap, RingHom.mem_ker, hε]
  have hI : Ideal.map φ (RingHom.ker (Bialgebra.counitAlgHom k O₂)) =
      RingHom.ker (Bialgebra.counitAlgHom k O₁) := by
    rw [← hker, Ideal.map_comap_of_surjective _ hφ.2]
  have hsurj : Function.Surjective (Bialgebra.counitAlgHom k O₁) :=
    fun r => ⟨algebraMap k O₁ r, by
      simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]⟩
  show ∀ e : O₁ ⧸ Ideal.map φ (RingHom.ker (Bialgebra.counitAlgHom k O₂)),
    IsIdempotentElem e → e = 0 ∨ e = 1
  rw [hI]
  intro e he
  set g := Ideal.quotientKerAlgEquivOfSurjective hsurj
  have hge : IsIdempotentElem (g e) := by
    unfold IsIdempotentElem; rw [← map_mul, he.eq]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hge with h | h
  · left; exact g.injective (by rw [h, map_zero])
  · right; exact g.injective (by rw [h, map_one])

/-- `𝒪(μ₂) = ℚ[ℤ/2]`. -/
abbrev Mu2 := AddMonoidAlgebra ℚ (ZMod 2)

/-- The homomorphism `μ₂ → 1` (comorphism the unit `ℚ → ℚ[ℤ/2]`). -/
noncomputable abbrev toTrivial : ℚ →ₐc[ℚ] Mu2 := Bialgebra.unitBialgHom ℚ Mu2

theorem ofAdd_one_mul_self : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by
  decide

/-- `μ₂ → 1` is not of type A (not injective). -/
theorem mu2_not_isTypeA : ¬ toTrivial.IsTypeA := by
  intro hs
  obtain ⟨r, hr⟩ := hs (AddMonoidAlgebra.of ℚ (ZMod 2) (Multiplicative.ofAdd 1))
  have hr' : algebraMap ℚ Mu2 r = AddMonoidAlgebra.of ℚ (ZMod 2) (Multiplicative.ofAdd 1) := hr
  have hc := congrArg (Coalgebra.counit (R := ℚ)) hr'
  rw [Bialgebra.counit_algebraMap] at hc
  have h1 :
      Coalgebra.counit (R := ℚ) (AddMonoidAlgebra.of ℚ (ZMod 2) (Multiplicative.ofAdd 1)) = 1 :=
    (AddMonoidAlgebra.isGroupLikeElem_of (R := ℚ) (A := ℚ) (M := ZMod 2) _).counit_eq_one
  rw [hc.trans h1, map_one, ← map_one (AddMonoidAlgebra.of ℚ (ZMod 2))] at hr'
  exact absurd (AddMonoidAlgebra.of_injective hr') (by decide)

/-- `μ₂ → 1` is surjective but not of type B: its kernel `μ₂` is disconnected. -/
theorem mu2_not_isTypeB : ¬ toTrivial.IsTypeB := by
  rintro ⟨-, h⟩
  obtain ⟨x, hxdef⟩ : ∃ x : Mu2, x = AddMonoidAlgebra.of ℚ (ZMod 2) (Multiplicative.ofAdd 1) :=
    ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : Mu2, c = algebraMap ℚ Mu2 (1 / 2) := ⟨_, rfl⟩
  have hx : x * x = 1 := by rw [hxdef, ← map_mul, ofAdd_one_mul_self, map_one]
  have hc : c + c = 1 := by
    rw [hcdef, ← map_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num, map_one]
  have he : IsIdempotentElem (c * (1 + x)) := by
    unfold IsIdempotentElem; linear_combination (c * c) * hx + ((1 + x) * c) * hc
  have hI : Ideal.map toTrivial (RingHom.ker (Bialgebra.counitAlgHom ℚ ℚ)) = ⊥ := by
    rw [Bialgebra.counitAlgHom_self, (RingHom.ker_eq_bot_iff_eq_zero _).mpr (fun y hy => hy),
      Ideal.map_bot]
  rcases h (Ideal.Quotient.mk _ (c * (1 + x)))
      (by unfold IsIdempotentElem; rw [← map_mul, he.eq]) with h0 | h1
  · rw [Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_bot] at h0
    have hneg : x = -1 := by linear_combination 2 * h0 - (1 + x) * hc
    have hcx : Coalgebra.counit (R := ℚ) x = 1 := by
      rw [hxdef]; exact (AddMonoidAlgebra.isGroupLikeElem_of (R := ℚ) (A := ℚ) _).counit_eq_one
    rw [hneg, map_neg, Bialgebra.counit_one] at hcx
    norm_num at hcx
  · rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, hI, Ideal.mem_bot, sub_eq_zero] at h1
    have hx1 : x = 1 := by linear_combination 2 * h1 - (1 + x) * hc
    rw [hxdef, ← map_one (AddMonoidAlgebra.of ℚ (ZMod 2))] at hx1
    exact absurd (AddMonoidAlgebra.of_injective hx1) (by decide)

end TypeAB

end GeometricLanglands.ArthurInductionSanity
