import Canon.AlgebraicGeometry.Stack.ClassifyingStack
import Canon.Lemmas.Comodule.Grothendieck
import Canon.Published3.CharacterStack.ConjugationCoaction
import Canon.Published3.CharacterStack.FreeEquivariantAdjunction
import Canon.Published3.CharacterStack.FreeEquivariantModule
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests of free equivariant modules

* The group acts on both factors of `A ⊗ V`. On the functions on the representations of a group it
  acts by conjugation, and on the functions on a line a generator of weight `m` gives the free
  graded module with its degrees shifted by `m`.
* As a module `A ⊗ V` is free. The functions on a fixed point of the line are an equivariant module
  that is not free.
* The free modules on finite-dimensional representations generate, and they form the library's
  category of free equivariant sheaves.
-/

noncomputable section

universe u

namespace Published3.EquivariantModule

open CategoryTheory TensorProduct Polynomial LaurentPolynomial AlgebraicGeometry.AffineGroupScheme

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {P : RightComodule k H A}

/-- The action of a point of the group on a representation. -/
def act (M : Comod.{u, u, u} k H) (g : H →ₐ[k] k) : M.carrier →ₗ[k] M.carrier :=
  (TensorProduct.rid k M.carrier).toLinearMap ∘ₗ g.toLinearMap.lTensor M.carrier ∘ₗ M.coact

/-- The group acts on both factors: `g (a ⊗ v) = g a ⊗ g v`. -/
theorem act_freeObj (hP : P.IsAlgebraCoaction) (V : Comod.{u, u, u} k H) (g : H →ₐ[k] k) (a : A)
    (v : V.carrier) :
    act (freeObj hP V).comod g (a ⊗ₜ[k] v) = act P.asComod g a ⊗ₜ[k] act V g v := by
  have key : ∀ (s : A ⊗[k] H) (r : V.carrier ⊗[k] H), TensorProduct.rid k (A ⊗[k] V.carrier)
      (g.toLinearMap.lTensor (A ⊗[k] V.carrier) (Comod.mulTensor k A V.carrier H (s ⊗ₜ r))) =
        TensorProduct.rid k A (g.toLinearMap.lTensor A s) ⊗ₜ[k]
          TensorProduct.rid k V.carrier (g.toLinearMap.lTensor V.carrier r) := by
    intro s r
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | tmul b h =>
      induction r using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul w c => simp [mul_smul, smul_tmul', smul_comm (g h)]
  exact key _ _

/-- The conjugation of representations of a group `Γ` is an action. -/
theorem isAlgebraCoaction_conjCoaction (k H Γ : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [Group Γ] : (CharacterStack.conjCoaction k H Γ).IsAlgebraCoaction :=
  RightComodule.isAlgebraCoaction_ofAlgHom _ _

/-- On the representations of a group `Γ` the group acts by conjugation: the value of `g (f ⊗ v)` at
a representation `ρ` is the vector `f(g⁻¹ ρ g) g v`. -/
theorem act_freeObj_conjCoaction {Γ : Type u} [Group Γ] (V : Comod.{u, u, u} k H)
    (ρ : Γ →* AffineGroup.Points k H k) (g : AffineGroup.Points k H k)
    (f : CharacterStack.RepAlgebra k H Γ) (v : V.carrier) :
    TensorProduct.lid k V.carrier ((CharacterStack.RepAlgebra.eval ρ).toLinearMap.rTensor V.carrier
      (act (freeObj (isAlgebraCoaction_conjCoaction k H Γ) V).comod g.hom (f ⊗ₜ[k] v))) =
      CharacterStack.RepAlgebra.eval ((MulAut.conj g⁻¹).toMonoidHom.comp ρ) f • act V g.hom v := by
  let F : CharacterStack.RepAlgebra k H Γ ⊗[k] H →ₐ[k] k :=
    Algebra.TensorProduct.lift (CharacterStack.RepAlgebra.eval ρ) g.hom fun _ _ => Commute.all _ _
  have hF : F.comp (CharacterStack.conjHom k H Γ) =
      CharacterStack.RepAlgebra.eval ((MulAut.conj g⁻¹).toMonoidHom.comp ρ) := by
    refine CharacterStack.algHom_ext_universalRep fun γ => ?_
    have h1 : AffineGroup.Points.map F
        (CharacterStack.rightPoint k H (CharacterStack.RepAlgebra k H Γ)) = g :=
      AffineGroup.Points.ext fun h => by simp [CharacterStack.rightPoint, F]
    have h2 : F.comp Algebra.TensorProduct.includeLeft = CharacterStack.RepAlgebra.eval ρ :=
      AlgHom.ext fun a => by simp [F]
    have h3 (σ : Γ →* AffineGroup.Points k H k) : AffineGroup.Points.map
        (CharacterStack.RepAlgebra.eval σ) (CharacterStack.universalRep γ) = σ γ :=
      CharacterStack.RepAlgebra.map_eval_coordHom σ γ
    rw [CharacterStack.map_comp_conjHom, h1, h2, h3, h3]
    simp
  have key (z : CharacterStack.RepAlgebra k H Γ ⊗[k] H) : CharacterStack.RepAlgebra.eval ρ
      (TensorProduct.rid k _ (g.hom.toLinearMap.lTensor _ z)) = F z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a h => simp [F, mul_comm]
  rw [act_freeObj, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ← hF]
  exact congrArg (· • act V g.hom v) (key _)

/-- The functor sends a map `f` of representations to `a ⊗ v ↦ a ⊗ f v`. -/
theorem free_map_tmul (hP : P.IsAlgebraCoaction) {V W : Comod.{u, u, u} k H} (f : V ⟶ W) (a : A)
    (v : V.carrier) : Comod.Hom.toLinearMap ((forget P).map ((free hP).map f)) (a ⊗ₜ[k] v) =
      a ⊗ₜ[k] Comod.Hom.toLinearMap f v :=
  rfl

/-- The representation `V` lies in the value of the functor at `V`, as the tensors `1 ⊗ v`. -/
theorem coact_free_one (hP : P.IsAlgebraCoaction) (V : Comod.{u, u, u} k H) (v : V.carrier) :
    ((free hP).obj V).comod.coact ((1 : A) ⊗ₜ[k] v) =
      (TensorProduct.mk k A V.carrier 1).rTensor H (V.coact v) :=
  (congrArg (fun z => Comod.mulTensor k A V.carrier H (z ⊗ₜ V.coact v)) hP.coact_one).trans
    (RightComodule.mulTensor_one _)

/-- The `A`-module `A ⊗ V` is free, and its rank is the dimension of `V`. -/
theorem finrank_freeObj [Nontrivial A] (hP : P.IsAlgebraCoaction) (V : Comod.{u, u, u} k H) :
    Module.Free A (freeObj hP V).comod.carrier ∧
      Module.finrank A (freeObj hP V).comod.carrier = Module.finrank k V.carrier :=
  ⟨inferInstanceAs (Module.Free A (A ⊗[k] V.carrier)), Module.finrank_baseChange⟩

/-- The generators are finite modules. -/
theorem finite_of_freeGenerators (hP : P.IsAlgebraCoaction) {M : EquivariantModule P}
    (hM : freeGenerators hP M) : Module.Finite A M.comod.carrier := by
  obtain ⟨V⟩ := hM
  exact inferInstanceAs (Module.Finite A (A ⊗[k] V.carrier))

/-- The generators generate: maps of equivariant modules that agree after every map from a generator
are equal. -/
theorem isSeparating_freeGenerators (hP : P.IsAlgebraCoaction) :
    (freeGenerators hP).IsSeparating := by
  intro M N f g h
  refine RightComodule.EquivariantModule.Hom.ext (LinearMap.ext fun m => ?_)
  obtain ⟨d, i, -, w, rfl⟩ := Comod.exists_finite_mono_mem M.comod m
  have h1 := congrArg (fun q : RightComodule.EquivariantModule.Hom _ _ =>
    q.toLinearMap ((1 : A) ⊗ₜ[k] w)) (h (freeObj hP (Comod.coordComod d))
      ⟨(⟨Comod.coordComod d⟩ : FDComod.{u, u} k H)⟩
      ((free hP).map i ≫ (freeAdjunction hP).counit.app M))
  have h2 : ((free hP).map i ≫ (freeAdjunction hP).counit.app M :
      RightComodule.EquivariantModule.Hom _ _).toLinearMap ((1 : A) ⊗ₜ[k] w) =
        Comod.Hom.toLinearMap i w := one_smul A _
  exact (congrArg f.toLinearMap h2).symm.trans (h1.trans (congrArg g.toLinearMap h2))

/-- The library's category of free equivariant sheaves, as equivariant modules. -/
def ofFreeSheaf (πA : RightComoduleAlgebra k H A) :
    FreeEquivariantSheaf A πA ⥤ EquivariantModule πA.toRightComodule where
  obj V := freeObj ⟨πA.coact_one, πA.coact_mul⟩ V.rep.comodule.asComod
  map f := ⟨{ f.hom with map_smul' := f.linear }, f.comm⟩

/-- The category of free equivariant sheaves is the full subcategory of the generators. -/
theorem fullyFaithful_ofFreeSheaf (πA : RightComoduleAlgebra k H A) :
    Nonempty (ofFreeSheaf πA).FullyFaithful ∧ ∀ M,
      freeGenerators ⟨πA.coact_one, πA.coact_mul⟩ M ↔ ∃ V, (ofFreeSheaf πA).obj V = M := by
  refine ⟨⟨{ preimage := fun f => ⟨f.toLinearMap.restrictScalars k, fun a x =>
      f.toLinearMap.map_smul a x, f.comm⟩ }⟩, fun M => ⟨?_, ?_⟩⟩
  · rintro ⟨V⟩
    exact ⟨⟨⟨V.carrier, ⟨V.coact, V.coassoc, LinearMap.ext fun v =>
      (congrArg (TensorProduct.rid k V.carrier) (V.counit_apply v)).trans (by simp)⟩⟩⟩, rfl⟩
  · rintro ⟨V, rfl⟩
    exact ⟨(⟨V.rep.comodule.asComod⟩ : FDComod.{u, u} k H)⟩

/-! ### The multiplicative group acting on the line -/

/-- The multiplicative group acts on the functions on the line by `t X = X ⊗ T`. -/
def scaling (k : Type u) [Field k] : k[X] →ₐ[k] k[X] ⊗[k] k[T;T⁻¹] := aeval (X ⊗ₜ[k] T 1)

theorem scaling_monomial (n : ℕ) (c : k) : scaling k (monomial n c) = monomial n c ⊗ₜ[k] T n := by
  rw [scaling, aeval_monomial, Algebra.TensorProduct.tmul_pow, T_pow, ← Algebra.smul_def,
    smul_tmul', ← C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul, mul_one]

/-- The functions on the line as a comodule. -/
def line (k : Type u) [Field k] : RightComodule k k[T;T⁻¹] k[X] :=
  .ofAlgHom (scaling k) (by
    refine Polynomial.lhom_ext' fun n => LinearMap.ext fun c => ?_
    simp [scaling_monomial]) (by
    refine Polynomial.lhom_ext' fun n => LinearMap.ext fun c => ?_
    simp [scaling_monomial])

/-- The one-dimensional representation of weight `m`. -/
abbrev weight (k : Type u) [Field k] (m : ℤ) : Comod.{u, u, u} k k[T;T⁻¹] where
  carrier := k
  coact := (TensorProduct.mk k k k[T;T⁻¹]).flip (T m)
  coassoc := by
    ext
    simp
  counit := by
    ext
    simp

/-- The free graded module on a generator of weight `m`: the weight of `X ^ n ⊗ 1` is `n + m`. -/
theorem coact_freeObj_weight (m : ℤ) (n : ℕ) :
    (freeObj (P := line k) (RightComodule.isAlgebraCoaction_ofAlgHom _ _) (weight k m)).comod.coact
      ((X ^ n : k[X]) ⊗ₜ[k] (1 : k)) = ((X ^ n : k[X]) ⊗ₜ[k] (1 : k)) ⊗ₜ[k] T (n + m) := by
  have h := scaling_monomial (k := k) n 1
  rw [monomial_one_right_eq_X_pow] at h
  exact (congrArg (fun z => Comod.mulTensor k k[X] k k[T;T⁻¹] (z ⊗ₜ (1 ⊗ₜ T m))) h).trans
    (by rw [Comod.mulTensor_tmul, T_add])

/-- The polynomials act on the constants through their value at zero. -/
abbrev evalModule (k : Type u) [Field k] : Module k[X] k := Module.compHom k (evalRingHom (0 : k))

section Origin

attribute [local instance] evalModule

local instance (k : Type u) [Field k] : IsScalarTower k k[X] k :=
  ⟨fun c p v => (congrArg (· * v) (eval_smul c p 0)).trans (mul_assoc c (eval 0 p) v)⟩

/-- The functions on the origin, which is fixed: the constants, on which `X` acts as zero. -/
def origin (k : Type u) [Field k] : EquivariantModule (line k) where
  comod := weight k 0
  module := evalModule k
  tower := inferInstanceAs (IsScalarTower k k[X] k)
  coact_smul p c := by
    change (eval 0 p * c) ⊗ₜ[k] (T 0 : k[T;T⁻¹]) =
      RightComodule.tensorAct k[T;T⁻¹] k (scaling k p) (c ⊗ₜ[k] T 0)
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [eval_add, add_mul, add_tmul, hp, hq, map_add, map_add,
        LinearMap.add_apply]
    | monomial n a =>
      rw [scaling_monomial, RightComodule.tensorAct_tmul, ← T_add, add_zero]
      change _ = (eval 0 (monomial n a) * c) ⊗ₜ[k] _
      rcases n.eq_zero_or_pos with rfl | hn
      · rfl
      · simp [hn.ne']

end Origin

/-- The origin is an equivariant sheaf on the line that is not free. -/
theorem isEmpty_origin_iso (V : Comod.{u, u, u} k k[T;T⁻¹]) : IsEmpty (origin k ≅
    freeObj (P := line k) (RightComodule.isAlgebraCoaction_ofAlgHom _ _) V) := by
  refine ⟨fun e => ?_⟩
  let f : RightComodule.EquivariantModule.Hom _ _ := e.hom
  let g : RightComodule.EquivariantModule.Hom _ _ := e.inv
  let z : k[X] ⊗[k] V.carrier := f.toLinearMap (1 : k)
  have h1 : (X : k[X]) • z = 0 := (f.toLinearMap.map_smul X (1 : k)).symm.trans <|
    (congrArg f.toLinearMap ((mul_one (eval 0 (X : k[X]))).trans eval_X)).trans (map_zero _)
  have h2 : z = 0 := (smul_eq_zero.1 h1).resolve_left X_ne_zero
  have h3 : g.toLinearMap z = (1 : k) :=
    congrArg (fun q : RightComodule.EquivariantModule.Hom _ _ => q.toLinearMap (1 : k)) e.hom_inv_id
  exact one_ne_zero (α := k) (h3.symm.trans ((congrArg g.toLinearMap h2).trans (map_zero _)))

end Published3.EquivariantModule

end
