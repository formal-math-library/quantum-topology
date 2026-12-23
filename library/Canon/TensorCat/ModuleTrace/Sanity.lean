import Canon.TensorCat.ModuleTrace
import Canon.CategoryTheory.Monoidal.Action.Linear
import Canon.Hopf.FDRep.Pivotal
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.TensorCat.ModuleTraceModels
import Canon.Lemmas.TensorCat.RegularModuleTrace
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecSpherical

/-!
# Tests for module traces

A pivotal fusion category acts on itself, and its left trace is a module trace.  When `X` acts, a
module trace is multiplied by the dimension of `X`, and on a direct sum it is the sum of the traces of
the diagonal entries.

The signs with the pivotal structure of the sign character act on themselves.  The left trace is a
module trace: the even object has trace one and the odd one minus one.  Every module trace has
this ratio, none vanishes on the unit, and any two are proportional.  On two isomorphic copies of
every sign a module trace gives both copies the same value.  The partial trace over `X`, next to
the unit object, is the left trace of Barrett and Westbury.

The representations of a finite group over a field of characteristic zero act on themselves, and
the trace of linear maps is a module trace on them.
-/

namespace TensorCat.ModuleTraceSanity

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction PointedSkel ModuleTraceModels

/-- A pivotal fusion category acts on itself, and its left trace is a module trace. -/
theorem exists_moduleTrace_fusion (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsFusion k C] :
    ∃ Θ : ModuleTrace k C C, ∀ (X : C) (f : X ⟶ X),
      Θ.tr X f • 𝟙 (𝟙_ C) = PivotalCategoryB.leftTrace f := by
  refine ⟨regularModuleTrace k C, fun X f => ?_⟩
  change StateSum.scalarTraceForm k X f • 𝟙 (𝟙_ C) = _
  rw [StateSum.scalarTraceForm_apply k IsFusion.unit_end]
  obtain ⟨a, ha⟩ := (IsFusion.unit_end (k := k) (C := C)).2 (PivotalCategoryB.leftTrace f)
  exact endScalar_smul_self k ⟨a, ha⟩

section Pivotal

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {M : Type*} [Category M] [MonoidalLeftAction C M]

/-- The partial trace over `X` of `X ⊴ₗ g` is `g` with a loop labelled `X` beside it. -/
theorem actionPartialTrace_actionHomRight (X : C) {m : M} (g : m ⟶ m) :
    actionPartialTrace (X ⊴ₗ g) =
      (λₗ m).inv ≫ PivotalCategoryB.dim X ⊵ₗ m ≫ (λₗ m).hom ≫ g := by
  simp only [actionPartialTrace, PivotalCategoryB.dim, PivotalCategoryB.leftTrace, Category.comp_id]
  rw [← reassoc_of% tensor_actionHomRight (Xᘁ : C) X g, action_exchange_assoc, unit_actionHomRight]
  simp

/-- When `X` acts, a module trace is multiplied by the dimension of `X`. -/
theorem tr_actionHomRight {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [Preadditive M] [Linear k M]
    [IsLinearLeftAction k C M] (Θ : ModuleTrace k C M) {X : C} {d : k}
    (hd : PivotalCategoryB.dim X = d • 𝟙 (𝟙_ C)) {m : M} (g : m ⟶ m) :
    Θ.tr (X ⊙ₗ m) (X ⊴ₗ g) = d * Θ.tr m g := by
  rw [Θ.tr_action, actionPartialTrace_actionHomRight, hd, IsLinearLeftAction.smul_actionHomLeft]
  simp

/-- On a direct sum a module trace is the sum of the traces of the diagonal entries. -/
theorem tr_biprod {k : Type*} [Semiring k] [Preadditive M] [Linear k M] (Θ : ModuleTrace k C M)
    (m n : M) [HasBinaryBiproduct m n] (f : m ⊞ n ⟶ m ⊞ n) :
    Θ.tr (m ⊞ n) f =
      Θ.tr m (biprod.inl ≫ f ≫ biprod.fst) + Θ.tr n (biprod.inr ≫ f ≫ biprod.snd) := by
  rw [Θ.tr_comm, Θ.tr_comm biprod.inr, ← map_add, Category.assoc, Category.assoc,
    ← Preadditive.comp_add, biprod.total, Category.comp_id]

end Pivotal

/-- The partial trace over `X` of an endomorphism of `X ⊗ m` is `χ(X)⁻¹` times its scalar. -/
theorem actionPartialTrace_val {X m : Signs}
    (f : X ⊙ₗ m ⟶ X ⊙ₗ m) : (actionPartialTrace f).1 = ((signChar X.as)⁻¹ : ℚˣ) * f.1 := by
  simp [actionPartialTrace, PivotalCategoryB.pivotalIso]

/-- The weighted scalars are compatible with the action of the signs. -/
theorem weightedScalar_action (c : ℚ) (X : Signs) (m : Copies) (f : X ⊙ₗ m ⟶ X ⊙ₗ m) :
    weightedScalar c (X ⊙ₗ m) f = weightedScalar c m (actionPartialTrace f) := by
  refine congrArg ((if m.2 then c else 1) * ·) ?_
  change ((signChar (X.as * m.1.as))⁻¹ : ℚˣ) * f.hom.1 =
    ((signChar m.1.as)⁻¹ : ℚˣ) *
      (actionPartialTrace (C := Signs) (M := Signs) (X := X) (m := m.1) f.hom).1
  rw [actionPartialTrace_val, map_mul]
  simp
  ring

/-- The left trace of the signs is a module trace, with values `1` and `-1`. -/
theorem exists_moduleTrace : ∃ Θ : ModuleTrace ℚ Signs Signs,
    Θ.tr (𝟙_ Signs) (𝟙 _) = 1 ∧ Θ.tr (odd ⊗ 𝟙_ Signs) (𝟙 _) = -1 := by
  refine ⟨⟨signedScalar, signedScalar_comm, signedScalar_nondegenerate, fun X m f => ?_⟩, ?_, ?_⟩
  · change ((signChar (X.as * m.as))⁻¹ : ℚˣ) * f.1 = ((signChar m.as)⁻¹ : ℚˣ) * _
    simp [actionPartialTrace, PivotalCategoryB.pivotalIso]
    ring
  · simp [signedScalar]
  · simp [signedScalar, signChar]

/-- A module trace of the signs has opposite values on the two objects. -/
theorem tr_odd (Θ : ModuleTrace ℚ Signs Signs) :
    Θ.tr (odd ⊗ 𝟙_ Signs) (𝟙 _) = -Θ.tr (𝟙_ Signs) (𝟙 _) := by
  refine (Θ.tr_action odd (𝟙_ Signs) (𝟙 _)).trans ?_
  rw [← map_neg]
  refine congrArg _ (hom_ext ?_)
  simp [actionPartialTrace, PivotalCategoryB.pivotalIso, signChar]

/-- A module trace does not vanish on the unit. -/
theorem tr_unit_ne_zero (Θ : ModuleTrace ℚ Signs Signs) :
    Θ.tr (𝟙_ Signs) (𝟙 _) ≠ 0 := by
  intro h
  have h1 := Θ.nondegenerate (𝟙 (𝟙_ Signs)) fun g => by
    have e : g = g.1 • 𝟙 (𝟙_ Signs) := hom_ext (by simp)
    rw [Category.id_comp, e, map_smul, h, smul_zero]
  simpa using congrArg Subtype.val h1

/-- Any two module traces of the signs are proportional. -/
theorem exists_eq_smul (Θ Θ' : ModuleTrace ℚ Signs Signs) :
    ∃ z : ℚ, z ≠ 0 ∧ ∀ (m : Signs) (f : m ⟶ m), Θ'.tr m f = z * Θ.tr m f := by
  have key : ∀ (Φ : ModuleTrace ℚ Signs Signs) (m : Signs) (f : m ⟶ m),
      Φ.tr m f = (((signChar m.as)⁻¹ : ℚˣ) * f.1) * Φ.tr (𝟙_ Signs) (𝟙 _) := fun Φ m f => by
    have h := Φ.tr_action m (𝟙_ Signs) ((ρ_ m).hom ≫ f ≫ (ρ_ m).inv)
    have e : Φ.tr (m ⊙ₗ 𝟙_ Signs) ((ρ_ m).hom ≫ f ≫ (ρ_ m).inv) = Φ.tr m f := by
      change Φ.tr (m ⊗ 𝟙_ Signs) _ = _
      rw [Φ.tr_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← e, h, ← smul_eq_mul, ← map_smul]
    refine congrArg _ (hom_ext ?_)
    rw [actionPartialTrace_val]
    simp
  exact ⟨Θ'.tr (𝟙_ Signs) (𝟙 _) / Θ.tr (𝟙_ Signs) (𝟙 _),
    div_ne_zero (tr_unit_ne_zero Θ') (tr_unit_ne_zero Θ), fun m f => by
      rw [key Θ' m f, key Θ m f]
      field_simp [tr_unit_ne_zero Θ]⟩

/-- The two copies of the signs carry a module trace, with the values `1` and `-1` on both. -/
theorem exists_moduleTrace_copies : ∃ Θ : ModuleTrace ℚ Signs Copies, ∀ b,
    Θ.tr (copy (𝟙_ Signs) b) (𝟙 _) = 1 ∧ Θ.tr (copy odd b) (𝟙 _) = -1 := by
  refine ⟨⟨weightedScalar 1, fun {m n} f g => ?_,
    weightedScalar_nondegenerate one_ne_zero, weightedScalar_action 1⟩, fun b => ?_⟩
  · simp [weightedScalar, signedScalar_comm f.hom g.hom]
  · simp [weightedScalar, signedScalar, signChar]

/-- A module trace gives isomorphic objects, here the two copies of a sign, one value. -/
theorem tr_copy (Θ : ModuleTrace ℚ Signs Copies) (m : Signs) :
    Θ.tr (copy m false) (𝟙 _) = Θ.tr (copy m true) (𝟙 _) := by
  rw [← (copyIso m).hom_inv_id, Θ.tr_comm, Iso.inv_hom_id]

/-- A category with a module trace has arrows both ways: every arrow that is not zero has a composite
with an arrow back that is not zero. -/
theorem exists_comp_ne_zero {k : Type*} [Semiring k] {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] {M : Type*} [Category M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] (Θ : ModuleTrace k C M) {m n : M} {f : m ⟶ n}
    (hf : f ≠ 0) : ∃ g : n ⟶ m, f ≫ g ≠ 0 := by
  by_contra! h
  exact hf (Θ.nondegenerate f fun g => by rw [h g, map_zero])

/-- Next to the unit object the partial trace over `X` is the left trace. -/
theorem actionPartialTrace_eq_leftTrace {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] {X : C} (f : X ⟶ X) :
    actionPartialTrace (C := C) (M := C) (X := X) (m := 𝟙_ C)
        ((ρ_ X).hom ≫ f ≫ (ρ_ X).inv) = PivotalCategoryB.leftTrace f := by
  simp only [actionPartialTrace, PivotalCategoryB.leftTrace]
  change (λ_ (𝟙_ C)).inv ≫ _ ▷ 𝟙_ C ≫ (α_ _ X (𝟙_ C)).hom ≫
    (Xᘁ : C) ◁ ((ρ_ X).hom ≫ f ≫ (ρ_ X).inv) ≫ (α_ _ X (𝟙_ C)).inv ≫
      _ ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = _
  simp [MonoidalCategory.whiskerLeft_comp, unitors_equal, unitors_inv_equal]

section Representations

open Hopf TensorProduct

variable {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A]

/-- For the pivotal element `1` the coevaluation that closes a strand `X` on the left is the sum
of the tensors of dual bases. -/
theorem exists_coevaluation_eq_sum (h1 : IsPivotalElem k (1 : A)) (X : FDRep k A) :
    ∃ (ι : Type u) (_ : Fintype ι) (φ : ι → Module.Dual k X.V) (x : ι → X.V),
      (∀ t : X.V, ∑ i, φ i t • x i = t) ∧
        (η_ (Xᘁ : FDRep k A) ((Xᘁ : FDRep k A)ᘁ : FDRep k A) ≫
          (Xᘁ : FDRep k A) ◁ (FDRep.pivotalIso h1 X).inv).1 (1 : k) = ∑ i, φ i ⊗ₜ[k] x i := by
  let b := Module.Basis.ofVectorSpace k (Module.Dual k X.V)
  let p : Module.Dual k (Module.Dual k X.V) →ₗ[k] X.V := (FDRep.pivotalIso h1 X).inv.1
  have hinv : ∀ t : X.V, p (Module.Dual.eval k X.V t) = t := by
    intro t
    have h : Module.Dual.eval k X.V t = (FDRep.pivotalIso h1 X).hom.1 t := by
      change Module.Dual.eval k X.V t = Module.Dual.eval k X.V (X.ρ 1 t)
      rw [map_one, Module.End.one_apply]
    rw [h]
    exact LinearMap.congr_fun (congrArg Subtype.val (FDRep.pivotalIso h1 X).hom_inv_id) t
  refine ⟨Module.Basis.ofVectorSpaceIndex k (Module.Dual k X.V), inferInstance, b,
    fun i => p (b.coord i), fun t => ?_, ?_⟩
  · have h := congrArg p (b.sum_dual_apply_smul_coord (Module.Dual.eval k X.V t))
    simp only [hinv, map_sum, map_smul] at h
    exact h
  · change TensorProduct.map LinearMap.id p (coevaluation k (Module.Dual k X.V) 1) = _
    rw [coevaluation_apply_one, map_sum]
    rfl

/-- The functional `φ` on `X` contracts an element of `X ⊗ m`. -/
theorem evaluation_apply (X m : FDRep k A) (φ : Module.Dual k X.V) (t : X.V ⊗[k] m.V) :
    ((α_ (Xᘁ : FDRep k A) X m).inv ≫ ε_ X (Xᘁ : FDRep k A) ▷ m ≫ (λ_ m).hom).1 (φ ⊗ₜ[k] t) =
      TensorProduct.lid k m.V (φ.rTensor m.V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rfl
  | add s t hs ht => rw [TensorProduct.tmul_add, map_add, hs, ht, map_add, map_add]

/-- The trace of a partial trace is the trace. -/
theorem trace_actionPartialTrace (h1 : IsPivotalElem k (1 : A)) (X m : FDRep k A)
    (f : X ⊗ m ⟶ X ⊗ m) :
    LinearMap.trace k m.V (@actionPartialTrace _ _ _ _ (FDRep.pivotalCategory h1) _ _ _ X m f).1 =
      LinearMap.trace k (X.V ⊗[k] m.V) f.1 := by
  obtain ⟨ι, _, φ, x, hφ, hη⟩ := exists_coevaluation_eq_sum h1 X
  let L : ι → X.V ⊗[k] m.V →ₗ[k] m.V := fun i =>
    (TensorProduct.lid k m.V).toLinearMap ∘ₗ (φ i).rTensor m.V
  let J : ι → m.V →ₗ[k] X.V ⊗[k] m.V := fun i => TensorProduct.mk k X.V m.V (x i)
  have hf : (@actionPartialTrace _ _ _ _ (FDRep.pivotalCategory h1) _ _ _ X m f).1 =
      ∑ i, L i ∘ₗ f.1 ∘ₗ J i := by
    refine LinearMap.ext fun y => ?_
    have e : (@actionPartialTrace _ _ _ _ (FDRep.pivotalCategory h1) _ _ _ X m f).1 y =
        ((α_ (Xᘁ : FDRep k A) X m).inv ≫ ε_ X (Xᘁ : FDRep k A) ▷ m ≫ (λ_ m).hom).1
          (((α_ (Xᘁ : FDRep k A) X m).hom ≫ (Xᘁ : FDRep k A) ◁ f).1
            ((η_ (Xᘁ : FDRep k A) ((Xᘁ : FDRep k A)ᘁ : FDRep k A) ≫
              (Xᘁ : FDRep k A) ◁ (FDRep.pivotalIso h1 X).inv).1 (1 : k) ⊗ₜ[k] y)) := rfl
    rw [e, hη, TensorProduct.sum_tmul, map_sum, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => evaluation_apply X m (φ i) (f.1 (x i ⊗ₜ[k] y))
  have hid : ∑ i, J i ∘ₗ L i = LinearMap.id := by
    refine TensorProduct.ext' fun t y => ?_
    rw [LinearMap.sum_apply, LinearMap.id_apply]
    conv_rhs => rw [← hφ t, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [L, J, TensorProduct.smul_tmul]
  rw [hf, map_sum]
  calc ∑ i, LinearMap.trace k m.V (L i ∘ₗ f.1 ∘ₗ J i)
      = ∑ i, LinearMap.trace k (X.V ⊗[k] m.V) (f.1 ∘ₗ J i ∘ₗ L i) :=
        Finset.sum_congr rfl fun i _ => LinearMap.trace_comp_comm' _ _
    _ = LinearMap.trace k (X.V ⊗[k] m.V) (∑ i, f.1 ∘ₗ J i ∘ₗ L i) := (map_sum _ _ _).symm
    _ = _ := congrArg _ (LinearMap.ext fun t => by
        have h := congrArg f.1 (LinearMap.congr_fun hid t)
        rw [LinearMap.sum_apply, map_sum] at h
        rw [LinearMap.sum_apply]
        exact h)

/-- The sum of the conjugates of a linear map under a finite group is a morphism of
representations. -/
theorem exists_hom_eq_sum_conj {k G : Type u} [Field k] [Group G] [Fintype G]
    {M N : FDRep k (MonoidAlgebra k G)} (h : N.V →ₗ[k] M.V) :
    ∃ g : N ⟶ M, g.1 = ∑ c : G, M.ρ (MonoidAlgebra.of k G c) ∘ₗ h ∘ₗ
      N.ρ (MonoidAlgebra.of k G c⁻¹) := by
  refine ⟨⟨∑ c : G, M.ρ (MonoidAlgebra.of k G c) ∘ₗ h ∘ₗ N.ρ (MonoidAlgebra.of k G c⁻¹),
    FDRep.mem_intertwiners fun a => ?_⟩, rfl⟩
  induction a using MonoidAlgebra.induction_on with
  | of d =>
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.sum_apply,
      map_sum, ← Equiv.sum_comp (Equiv.mulLeft d)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e : N.ρ (MonoidAlgebra.of k G (d * c)⁻¹) (N.ρ (MonoidAlgebra.of k G d) x) =
        N.ρ (MonoidAlgebra.of k G c⁻¹) x := by
      rw [← Module.End.mul_apply, ← map_mul, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
    simp only [Equiv.coe_mulLeft, LinearMap.comp_apply, e]
    rw [map_mul, map_mul, Module.End.mul_apply]
  | add x y hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp, hx]

/-- The representations of a finite group over a field of characteristic zero, acting on
themselves, carry a module trace: the trace of linear maps.  For the trivial group these are the
vector spaces over themselves. -/
theorem exists_moduleTrace_group (k G : Type u) [Field k] [CharZero k] [Group G] [Finite G] :
    letI := FDRep.pivotalCategory
      (isSphericalElem_one_monoidAlgebra (R := k) (G := G)).toIsPivotalElem
    ∃ Θ : ModuleTrace k (FDRep k (MonoidAlgebra k G)) (FDRep k (MonoidAlgebra k G)),
      ∀ V f, Θ.tr V f = LinearMap.trace k V.V f.1 := by
  have := Fintype.ofFinite G
  let h1 := (isSphericalElem_one_monoidAlgebra (R := k) (G := G)).toIsPivotalElem
  let _ := FDRep.pivotalCategory h1
  refine ⟨⟨fun V => LinearMap.trace k V.V ∘ₗ (FDRep.intertwiners V V).subtype,
    fun f g => LinearMap.trace_comp_comm' f.1 g.1, fun {M N} f hf => FDRep.hom_ext ?_,
    fun X m f => (trace_actionPartialTrace h1 X m f).symm⟩, fun _ _ => rfl⟩
  have key : ∀ h : N.V →ₗ[k] M.V, LinearMap.trace k M.V (h ∘ₗ f.1) = 0 := fun h => by
    obtain ⟨g, hg⟩ := exists_hom_eq_sum_conj h
    have e : LinearMap.trace k M.V (g.1 ∘ₗ f.1) = 0 := hf g
    have hc : ∀ c : G, LinearMap.trace k M.V ((M.ρ (MonoidAlgebra.of k G c) ∘ₗ h ∘ₗ
        N.ρ (MonoidAlgebra.of k G c⁻¹)) ∘ₗ f.1) = LinearMap.trace k M.V (h ∘ₗ f.1) := fun c => by
      rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← f.2, LinearMap.trace_comp_comm',
        LinearMap.comp_assoc, LinearMap.comp_assoc, ← Module.End.mul_eq_comp (M.ρ _), ← map_mul,
        ← map_mul, inv_mul_cancel, map_one, map_one]
      rfl
    have hs : g.1 ∘ₗ f.1 = ∑ c : G, (M.ρ (MonoidAlgebra.of k G c) ∘ₗ h ∘ₗ
        N.ρ (MonoidAlgebra.of k G c⁻¹)) ∘ₗ f.1 := by
      refine LinearMap.ext fun x => ?_
      rw [hg, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.sum_apply]
      rfl
    rw [hs, map_sum, Finset.sum_congr rfl fun c _ => hc c, Finset.sum_const, nsmul_eq_mul,
      mul_eq_zero] at e
    exact e.resolve_left (Nat.cast_ne_zero.2 Finset.univ_nonempty.card_pos.ne')
  refine LinearMap.ext fun x => (Module.forall_dual_apply_eq_zero_iff k (f.1 x)).1 fun φ => ?_
  have e := key (φ.smulRight x)
  rwa [show φ.smulRight x ∘ₗ f.1 = (φ ∘ₗ f.1).smulRight x from rfl, LinearMap.trace_smulRight] at e

end Representations

end TensorCat.ModuleTraceSanity
