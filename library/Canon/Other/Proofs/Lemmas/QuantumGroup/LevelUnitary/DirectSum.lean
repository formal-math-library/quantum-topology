import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.Semisimple
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.Nonneg

/-!
# Orthogonal sums of form objects

A biproduct of form objects in a class of modules carries the orthogonal sum of their forms, for
which the projections are adjoint to the inclusions. So if a family of non-negative form objects
splits the quotient by negligible morphisms, every object of the quotient is isomorphic to a
non-negative form object.

## Main definitions and statements

* `Canon.FinDimModule.FormObject.orthogonalSum`
* `Canon.FinDimModule.Formed.exists_nonneg_iso`
-/

open CategoryTheory MonoidalCategory Limits ComplexConjugate
open scoped TensorProduct

noncomputable section

namespace Canon.FinDimModule

universe v

variable {H : Type v} [Ring H] [HopfAlgebra ℂ H] {P : ObjectProperty (FinDimModule ℂ H)}

theorem lin_sum {X Y : P.FullSubcategory} {J : Type*} (S : Finset J) (f : J → (X ⟶ Y)) :
    lin (∑ j ∈ S, f j) = ∑ j ∈ S, lin (f j) :=
  map_sum (AddMonoidHom.mk' (fun g : X ⟶ Y => lin g) fun _ _ => rfl) f S

variable [P.IsMonoidal] [BraidedCategory P.FullSubcategory] {σ : H → H}

/-- A form on the target, read on the source of a morphism. -/
def pullbackForm {W X : P.FullSubcategory} (p : W ⟶ X)
    (G : X.obj →ₗ⋆[ℂ] Module.Dual ℂ X.obj) : W.obj →ₗ⋆[ℂ] Module.Dual ℂ W.obj :=
  (lin p).dualMap.comp (G.comp (lin p))

omit [P.IsMonoidal] [BraidedCategory P.FullSubcategory] in
theorem pullbackForm_apply {W X : P.FullSubcategory} (p : W ⟶ X)
    (G : X.obj →ₗ⋆[ℂ] Module.Dual ℂ X.obj) (w w' : W.obj) :
    pullbackForm p G w w' = G (lin p w) (lin p w') :=
  rfl

/-- Braidings unitary for a form are unitary for its pullbacks. -/
theorem IsBraidUnitary.pullback {W X : P.FullSubcategory} (p : W ⟶ X)
    {G : X.obj →ₗ⋆[ℂ] Module.Dual ℂ X.obj} (hG : IsBraidUnitary σ X G) :
    IsBraidUnitary σ W (pullbackForm p G) := by
  intro Y K hK c c'
  have h₁ : ∀ (a : W.obj ⊗[ℂ] Y.obj) (d : Y.obj ⊗[ℂ] W.obj), flipPairing (pullbackForm p G) K a d =
      flipPairing G K ((lin p).rTensor Y.obj a) ((lin p).lTensor Y.obj d) := fun a d => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul x y =>
      induction d using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul y' x' => simp [flipPairing_tmul, pullbackForm_apply]
  have h₂ : ∀ (a : Y.obj ⊗[ℂ] W.obj) (d : W.obj ⊗[ℂ] Y.obj), flipPairing K (pullbackForm p G) a d =
      flipPairing K G ((lin p).lTensor Y.obj a) ((lin p).rTensor Y.obj d) := fun a d => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul y x =>
      induction d using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul x' y' => simp [flipPairing_tmul, pullbackForm_apply]
  have e₁ : (β_ Y W).hom ≫ p ▷ Y = Y ◁ p ≫ (β_ Y X).hom :=
    (BraidedCategory.braiding_naturality_right Y p).symm
  have e₂ : (β_ W Y).inv ≫ p ▷ Y = Y ◁ p ≫ (β_ X Y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
      BraidedCategory.braiding_naturality_left]
  rw [h₁, h₂, show (lin p).rTensor Y.obj (braidMap Y W c) = braidMap Y X ((lin p).lTensor Y.obj c)
      from LinearMap.congr_fun (congrArg lin e₁) c, hG Y K hK]
  exact congrArg _ (LinearMap.congr_fun (congrArg lin e₂) c').symm

/-- Braidings unitary for forms are unitary for their sum. -/
theorem IsBraidUnitary.sum {W : P.FullSubcategory} {J : Type*} (S : Finset J)
    {G : J → W.obj →ₗ⋆[ℂ] Module.Dual ℂ W.obj} (hG : ∀ j ∈ S, IsBraidUnitary σ W (G j)) :
    IsBraidUnitary σ W (∑ j ∈ S, G j) := by
  intro Y K hK c c'
  classical
  have hl : ∀ (T : Finset J) (a : W.obj ⊗[ℂ] Y.obj) (d : Y.obj ⊗[ℂ] W.obj),
      flipPairing (∑ j ∈ T, G j) K a d = ∑ j ∈ T, flipPairing (G j) K a d := fun T a d => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, Finset.sum_add_distrib]
    | tmul x y =>
      induction d using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb, Finset.sum_add_distrib]
      | tmul y' x' => simp [flipPairing_tmul, LinearMap.sum_apply, Finset.mul_sum]
  have hr : ∀ (T : Finset J) (a : Y.obj ⊗[ℂ] W.obj) (d : W.obj ⊗[ℂ] Y.obj),
      flipPairing K (∑ j ∈ T, G j) a d = ∑ j ∈ T, flipPairing K (G j) a d := fun T a d => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, Finset.sum_add_distrib]
    | tmul y x =>
      induction d using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb, Finset.sum_add_distrib]
      | tmul x' y' => simp [flipPairing_tmul, LinearMap.sum_apply, Finset.sum_mul]
  rw [hl, hr]
  exact Finset.sum_congr rfl fun j hj => hG j hj Y K hK c c'

variable [RightRigidCategory P.FullSubcategory] [RibbonCategory P.FullSubcategory]

namespace FormObject

variable {J : Type} [Fintype J] (A : J → FormObject P σ) (b : Bicone fun j => (A j).obj)
  (hb : ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt)

/-- The orthogonal sum of form objects on a biproduct of their modules. -/
def orthogonalSum : FormObject P σ where
  obj := b.pt
  form := ∑ j, pullbackForm (b.π j) (A j).form
  invariant u w w' := by
    simp only [LinearMap.sum_apply, pullbackForm_apply, lin_comm]
    exact Finset.sum_congr rfl fun j _ => (A j).invariant u _ _
  surjective φ := by
    choose a ha using fun j => (A j).surjective ((lin (b.ι j)).dualMap φ)
    refine ⟨∑ j, lin (b.ι j) (a j), LinearMap.ext fun w => ?_⟩
    have e : ∀ j, lin (b.π j) (∑ i, lin (b.ι i) (a i)) = a j := fun j => by
      rw [map_sum, Finset.sum_eq_single j]
      · exact LinearMap.congr_fun (congrArg lin (bicone_ι_π_self b j)) (a j)
      · intro i _ hi
        exact LinearMap.congr_fun (congrArg lin (bicone_ι_π_ne b hi)) (a i)
      · simp
    simp only [LinearMap.sum_apply, pullbackForm_apply, e, ha, LinearMap.dualMap_apply]
    rw [← map_sum]
    refine congrArg φ ?_
    have := LinearMap.congr_fun (congrArg lin hb) w
    rw [lin_sum, LinearMap.sum_apply] at this
    exact this
  conj_form w w' := by
    simp only [LinearMap.sum_apply, pullbackForm_apply, map_sum, (A _).conj_form]
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    have hn : (RibbonCategory.twist b.pt).inv ≫ b.π j =
        b.π j ≫ (RibbonCategory.twist (A j).obj).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, RibbonCategory.twist_naturality]
    exact (LinearMap.congr_fun (congrArg lin hn) w').symm
  unitary := IsBraidUnitary.sum _ fun j _ => (A j).unitary.pullback (b.π j)

/-- The adjoint of an inclusion in an orthogonal sum is the projection. -/
theorem dagger_orthogonalSum_ι (j : J) :
    dagger (A := A j) (B := orthogonalSum A b hb) (b.ι j) = b.π j :=
  dagger_eq fun x (w : b.pt.obj) => by
    show (A j).form x (lin (b.π j) w) =
      (∑ i, pullbackForm (b.π i) (A i).form) (lin (b.ι j) x) w
    simp only [LinearMap.sum_apply, pullbackForm_apply]
    rw [Finset.sum_eq_single j]
    · rw [show lin (b.π j) (lin (b.ι j) x) = x from
        LinearMap.congr_fun (congrArg lin (bicone_ι_π_self b j)) x]
    · intro i _ hi
      rw [show lin (b.π i) (lin (b.ι j) x) = 0 from
        LinearMap.congr_fun (congrArg lin (bicone_ι_π_ne b (Ne.symm hi))) x]
      simp
    · simp

end FormObject

namespace Formed

variable [HasFiniteBiproducts P.FullSubcategory] {Q : FormObject P σ → Prop} [IsTensorClosed Q]
  {U : MonoidalDagger (Formed Q)}

/-- If non-negative form objects split the quotient by negligible morphisms, every object of the
quotient is isomorphic to a non-negative form object. -/
theorem exists_nonneg_iso (hQ : ∀ A, Q A)
    (hU : ∀ {A B : Formed Q} (f : A.1.obj ⟶ B.1.obj),
      U.dagger (ofHom f) = ofHom (FormObject.dagger f))
    {ι : Type} {s : ι → Formed Q} (hs : IsSplittingFamily ℂ fun i => forget.obj (s i))
    (hnn : ∀ i, U.IsNonnegObject s (s i)) (X : NegligibleQuotient P.FullSubcategory) :
    ∃ A : Formed Q, U.IsNonnegObject s A ∧ Nonempty (forget.obj A ≅ X) := by
  classical
  obtain ⟨n, idx, b', ⟨hb'⟩, rfl⟩ := hs.exists_fin_bicone X
  let F := NegligibleQuotient.functor P.FullSubcategory
  let b : Bicone fun a => (s (idx a)).1.obj := biproduct.bicone fun a => (s (idx a)).1.obj
  have hb : ∑ a, b.π a ≫ b.ι a = 𝟙 b.pt := biproduct.total
  let A : Formed Q := ⟨FormObject.orthogonalSum (fun a => (s (idx a)).1) b hb, hQ _⟩
  refine ⟨A, .of_resolution (fun a => ofHom (A := s (idx a)) (B := A) (b.ι a)) ?_
    fun a => hnn (idx a), ⟨((isBilimitOfPreserves F
      (biproduct.isBilimit fun a => (s (idx a)).1.obj)).isLimit.conePointUniqueUpToIso
        hb'.isLimit)⟩⟩
  refine InducedCategory.hom_ext ((?_ : _ = F.map (∑ a, b.π a ≫ b.ι a)).trans
    ((congrArg F.map hb).trans (F.map_id _)))
  rw [F.map_sum]
  refine (Functor.map_sum forget _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [show U.dagger (ofHom (A := s (idx a)) (B := A) (b.ι a)) =
      ofHom (A := A) (B := s (idx a)) (b.π a) from (hU _).trans
        (congrArg ofHom (FormObject.dagger_orthogonalSum_ι (fun a => (s (idx a)).1) b hb a))]
  exact (F.map_comp _ _).symm

end Formed

end Canon.FinDimModule

end
