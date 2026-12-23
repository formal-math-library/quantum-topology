/-
Tests for equivariant modules on a representation variety.
-/
import Canon.CharacterStack.Points.Sanity
import Canon.Comodule.Category
import Canon.Lemmas.Published5.Skyscraper
import Canon.Published5.EquivariantModule
import Canon.Published5.HomCoordinateRing.Sanity
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Tests for equivariant modules on a representation variety

* the conjugation action sends the function `f` to the function `(ρ, g) ↦ f (g⁻¹ ρ g)`
  (`lift_conjugation`); for the free group on two generators it is the diagonal conjugation on
  `G × G` (`map_pairConjugation`);
* the functions on the representation variety are an algebra in the monoidal category of
  representations of the group scheme, and equivariant modules are the modules over this algebra,
  for Mathlib's notion of a module in a monoidal category (`isEquivalence_toMod`);
* every representation generates a free equivariant module (`free`, `existsUnique_hom_free`);
* a point `g` of the group scheme carries an element of an equivariant module that is supported at a
  homomorphism `ρ` to one that is supported at `g ρ g⁻¹` (`smul_act`); so an invariant element
  supported at a homomorphism whose values do not commute with the group exists on no equivariant
  module (`conj_eq_self`, `exists_not_exists`);
* for the group with one element, equivariant modules are the representations of the group scheme
  (`isEquivalence_forget`).
-/

namespace Published5.EquivariantModule

noncomputable section

open AffineGroup CategoryTheory MonoidalCategory TensorProduct

universe u

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Γ : Type u} [Group Γ]

section Conjugation

/-- The value of the conjugation action on a function `f` at a homomorphism `ρ` and a point `g` of
the group scheme is the value of `f` at the conjugate of `ρ` by `g`. -/
theorem lift_conjugation {R : Type u} [CommRing R] [Algebra k R] (ρ : Γ →* Points k H R)
    (g : Points k H R) (f : HomCoordinateRing k H Γ) :
    Algebra.TensorProduct.lift (HomCoordinateRing.eval ρ) g.hom (fun _ _ => Commute.all _ _)
        (conjugation k H Γ f) =
      HomCoordinateRing.eval ((MulAut.conj g⁻¹).toMonoidHom.comp ρ) f := by
  let e := Algebra.TensorProduct.lift (HomCoordinateRing.eval ρ) g.hom fun _ _ => Commute.all _ _
  suffices h : e.comp (conjugation k H Γ) =
      HomCoordinateRing.eval ((MulAut.conj g⁻¹).toMonoidHom.comp ρ) from AlgHom.congr_fun h f
  refine HomCoordinateRing.algHom_ext fun γ => ?_
  have h₁ : Points.map e (Points.of Algebra.TensorProduct.includeRight) = g :=
    Points.ext fun h => by simp [e]
  have h₂ : e.comp Algebra.TensorProduct.includeLeft = HomCoordinateRing.eval ρ :=
    Algebra.TensorProduct.lift_comp_includeLeft _ _ _
  rw [Points.map_comp, map_conjugation_universal, map_mul, map_mul, map_inv, h₁, ← Points.map_comp,
    h₂, HomCoordinateRing.map_eval_universal, HomCoordinateRing.map_eval_universal]
  simp

variable (k H) in
/-- The diagonal conjugation on `G × G`, as a coaction on functions: the functions `a ⊗ 1` and
`1 ⊗ b` go to the functions `(x, y, g) ↦ a (g⁻¹ x g)` and `(x, y, g) ↦ b (g⁻¹ y g)`. -/
def pairConjugation : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H :=
  let x : Points k H ((H ⊗[k] H) ⊗[k] H) :=
    Points.of (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft)
  let y : Points k H ((H ⊗[k] H) ⊗[k] H) :=
    Points.of (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight)
  let g : Points k H ((H ⊗[k] H) ⊗[k] H) := Points.of Algebra.TensorProduct.includeRight
  Algebra.TensorProduct.lift (g⁻¹ * x * g).hom (g⁻¹ * y * g).hom fun _ _ => Commute.all _ _

/-- The diagonal conjugation on `G × G` is the conjugation action on the homomorphisms from the free
group on two generators. -/
theorem map_pairConjugation (f : H ⊗[k] H) :
    Algebra.TensorProduct.map (HomCoordinateRing.freeGroupMap k H) (AlgHom.id k H)
      (pairConjugation k H f) = conjugation k H _ (HomCoordinateRing.freeGroupMap k H f) := by
  let φ := HomCoordinateRing.freeGroupMap k H
  let e := Algebra.TensorProduct.map φ (AlgHom.id k H)
  have h₁ : ∀ (i : H →ₐ[k] H ⊗[k] H) (γ : FreeGroup (ULift.{u} Bool)),
      φ.comp i = (HomCoordinateRing.universal γ).hom →
      (e.comp ((Points.of Algebra.TensorProduct.includeRight)⁻¹ * Points.of
        (Algebra.TensorProduct.includeLeft.comp i) *
          Points.of Algebra.TensorProduct.includeRight).hom) =
        (conjugation k H _).comp (HomCoordinateRing.universal γ).hom := fun i γ h => by
    have h₂ : Points.map e (Points.of Algebra.TensorProduct.includeRight) =
        Points.of (Algebra.TensorProduct.includeRight : H →ₐ[k] _) :=
      Points.ext fun h => by simp [e]
    have h₃ : Points.map e (Points.of (Algebra.TensorProduct.includeLeft.comp i)) =
        Points.map Algebra.TensorProduct.includeLeft (HomCoordinateRing.universal γ) :=
      Points.ext fun a => congrArg (· ⊗ₜ[k] (1 : H)) (AlgHom.congr_fun h a)
    have h₄ := map_conjugation_universal (k := k) (H := H) γ
    rw [← h₂, ← h₃, ← map_inv, ← map_mul, ← map_mul] at h₄
    exact congrArg Points.hom h₄.symm
  refine AlgHom.congr_fun (φ₁ := e.comp (pairConjugation k H)) (φ₂ := (conjugation k H _).comp φ)
    (Algebra.TensorProduct.ext ?_ ?_) f
  · have h₂ : φ.comp Algebra.TensorProduct.includeLeft =
        (HomCoordinateRing.universal (FreeGroup.of ⟨false⟩)).hom :=
      Algebra.TensorProduct.lift_comp_includeLeft _ _ _
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, h₂, ← h₁ _ _ h₂, pairConjugation,
      Algebra.TensorProduct.lift_comp_includeLeft]
  · have h₂ : φ.comp Algebra.TensorProduct.includeRight =
        (HomCoordinateRing.universal (FreeGroup.of ⟨true⟩)).hom :=
      Algebra.TensorProduct.lift_comp_includeRight' _ _ fun _ _ => Commute.all _ _
    have h₃ : (pairConjugation k H).comp Algebra.TensorProduct.includeRight = _ :=
      Algebra.TensorProduct.lift_comp_includeRight' _ _ fun _ _ => Commute.all _ _
    refine (congrArg e.comp h₃).trans ((h₁ _ _ h₂).trans ?_)
    rw [← h₂]
    rfl

end Conjugation

section Mod

/-- An action of the functions on the representation variety is compatible with the multiplication
of the functions on the group scheme. -/
theorem rTensor_mulTensor {M : Type u} [AddCommGroup M] [Module k M]
    [Module (HomCoordinateRing k H Γ) M] [IsScalarTower k (HomCoordinateRing k H Γ) M]
    (μ : HomCoordinateRing k H Γ ⊗[k] M →ₗ[k] M) (hμ : ∀ f m, μ (f ⊗ₜ m) = f • m)
    (x : HomCoordinateRing k H Γ ⊗[k] H) (z : M ⊗[k] H) :
    μ.rTensor H (Comod.mulTensor k _ M H (x ⊗ₜ z)) = tensorSMul x z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul m g =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a h => simp [hμ]
    | add x x' hx hx' => simp only [add_tmul, map_add, LinearMap.add_apply, hx, hx']
  | add z w hz hw => simp only [tmul_add, map_add, hz, hw]

/-- The action on the functions themselves is the multiplication. -/
theorem tensorSMul_eq_mul (x y : HomCoordinateRing k H Γ ⊗[k] H) : tensorSMul x y = x * y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a h =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b g => simp
    | add y y' hy hy' => rw [map_add, hy, hy', mul_add]
  | add x x' hx hx' => rw [map_add, LinearMap.add_apply, hx, hx', add_mul]

variable (k H Γ) in
/-- The functions on the representation variety, as a representation of the group scheme. -/
def functions : Comod.{u, u, u} k H where
  carrier := HomCoordinateRing k H Γ
  coact := (conjugation k H Γ).toLinearMap
  coassoc := LinearMap.ext conjugation_coassoc
  counit := LinearMap.ext conjugation_counit

/-- The functions on the representation variety are an algebra in the category of
representations. -/
instance : MonObj (functions k H Γ) where
  one := Comod.ofHom (Algebra.linearMap k (HomCoordinateRing k H Γ)) (LinearMap.ext fun c => by
    change conjugation k H Γ (algebraMap k _ c) = algebraMap k _ c ⊗ₜ[k] (1 : H)
    rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply])
  mul := Comod.ofHom (LinearMap.mul' k (HomCoordinateRing k H Γ)) (TensorProduct.ext'
    fun f g : HomCoordinateRing k H Γ => (map_mul (conjugation k H Γ) f g).trans <|
      (tensorSMul_eq_mul _ _).symm.trans
        (rTensor_mulTensor (LinearMap.mul' k _) (fun _ _ => rfl) _ _).symm)
  one_mul := Comod.hom_ext (TensorProduct.ext' fun (c : k) (f : HomCoordinateRing k H Γ) =>
    (Algebra.smul_def c f).symm)
  mul_one := Comod.hom_ext (TensorProduct.ext' fun (f : HomCoordinateRing k H Γ) (c : k) =>
    (mul_comm _ _).trans (Algebra.smul_def c f).symm)
  mul_assoc := Comod.hom_ext (TensorProduct.ext_threefold
    fun f g h : HomCoordinateRing k H Γ => mul_assoc f g h)

/-- The action of the functions on an equivariant module. -/
def action (M : EquivariantModule k H Γ) :
    HomCoordinateRing k H Γ ⊗[k] M.rep.carrier →ₗ[k] M.rep.carrier :=
  TensorProduct.lift (Algebra.lsmul k k M.rep.carrier).toLinearMap

/-- An equivariant module is a module over the algebra of functions. -/
instance instModObj (M : EquivariantModule k H Γ) : ModObj (functions k H Γ) M.rep where
  smul := Comod.ofHom (action M) (TensorProduct.ext' fun f m =>
    (M.coact_smul f m).trans (rTensor_mulTensor (action M) (fun _ _ => rfl) _ _).symm)
  one_smul := Comod.hom_ext (TensorProduct.ext' fun (c : k) (m : M.rep.carrier) =>
    algebraMap_smul (HomCoordinateRing k H Γ) c m)
  mul_smul := Comod.hom_ext (TensorProduct.ext_threefold
    fun (f g : HomCoordinateRing k H Γ) (m : M.rep.carrier) => mul_smul f g m)

variable (k H Γ) in
/-- The functor from equivariant modules to the modules over the algebra of functions. -/
def toMod : EquivariantModule k H Γ ⥤ Mod (Comod.{u, u, u} k H) (functions k H Γ) where
  obj M := ⟨M.rep⟩
  map {M N} f := Mod.Hom.mk' ⟨f.1.restrictScalars k, LinearMap.ext f.2⟩
    (Comod.hom_ext (TensorProduct.ext' fun g m => f.1.map_smul g m))

/-- Equivariant modules are the modules, in the category of representations, over the algebra of
functions. -/
theorem isEquivalence_toMod : (toMod k H Γ).IsEquivalence where
  faithful := ⟨fun {M N f g} h => Subtype.ext (LinearMap.ext fun m =>
    congrArg (fun χ => Comod.Hom.toLinearMap (Mod.Hom.hom χ) m) h)⟩
  full := ⟨fun {M N} f => ⟨⟨{ Comod.Hom.toLinearMap f.hom with
    map_smul' := fun g m => congrArg (fun χ => Comod.Hom.toLinearMap χ (g ⊗ₜ[k] m))
      f.isModHom.smul_hom }, Comod.Hom.comm_apply f.hom⟩, rfl⟩⟩
  essSurj := ⟨fun N => by
    let smul : HomCoordinateRing k H Γ ⊗[k] N.X.carrier →ₗ[k] N.X.carrier :=
      Comod.Hom.toLinearMap N.mod.smul
    have h₁ : ∀ m, smul (1 ⊗ₜ m) = m := fun m => by
      have h := LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap N.mod.one_smul)
        ((1 : k) ⊗ₜ[k] m)
      change smul (algebraMap k (HomCoordinateRing k H Γ) 1 ⊗ₜ m) = (1 : k) • m at h
      rwa [map_one, one_smul] at h
    have h₂ : ∀ f g m, smul ((f * g) ⊗ₜ m) = smul (f ⊗ₜ smul (g ⊗ₜ m)) := fun f g m =>
      LinearMap.congr_fun (congrArg Comod.Hom.toLinearMap N.mod.mul_smul) ((f ⊗ₜ[k] g) ⊗ₜ[k] m)
    let : Module (HomCoordinateRing k H Γ) N.X.carrier :=
      { smul := fun f m => smul (f ⊗ₜ m)
        one_smul := h₁
        mul_smul := h₂
        smul_zero := fun f => by
          change smul (f ⊗ₜ 0) = 0
          rw [tmul_zero, map_zero]
        smul_add := fun f m n => by
          change smul (f ⊗ₜ (m + n)) = smul (f ⊗ₜ m) + smul (f ⊗ₜ n)
          rw [tmul_add, map_add]
        add_smul := fun f g m => by
          change smul ((f + g) ⊗ₜ m) = smul (f ⊗ₜ m) + smul (g ⊗ₜ m)
          rw [add_tmul, map_add]
        zero_smul := fun m => by
          change smul (0 ⊗ₜ m) = 0
          rw [zero_tmul, map_zero] }
    have : IsScalarTower k (HomCoordinateRing k H Γ) N.X.carrier := ⟨fun c f m => by
      change smul ((c • f) ⊗ₜ m) = c • smul (f ⊗ₜ m)
      rw [← smul_tmul', map_smul]⟩
    let M : EquivariantModule k H Γ := ⟨N.X, fun f m =>
      (Comod.Hom.comm_apply N.mod.smul (f ⊗ₜ m)).trans
        (rTensor_mulTensor smul (fun _ _ => rfl) _ _)⟩
    have h : instModObj M = N.mod :=
      ModObj.ext _ _ (Comod.hom_ext (TensorProduct.ext' fun _ _ => rfl))
    exact ⟨M, ⟨eqToIso (congrArg (@CategoryTheory.Mod.mk _ _ _ _ _ _ (functions k H Γ) _ N.X) h)⟩⟩⟩

end Mod

section Free

/-- The scalars act on a tensor product with functions on the group scheme through the first factor.
-/
theorem tensorSMul_algebraMap {M : Type u} [AddCommGroup M] [Module k M] (c : k) (z : M ⊗[k] H) :
    tensorSMul (Algebra.ofId k (k ⊗[k] H) c) z = c • z := by
  rw [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
    tensorSMul_one]

/-- The equivariant module freely generated by a representation: the tensor product of the functions
on the representation variety with the representation. -/
def free (V : Comod.{u, u, u} k H) : EquivariantModule k H Γ :=
  have hB : ∀ c : k, conjugation k H Γ (algebraMap k (HomCoordinateRing k H Γ) c) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k k (HomCoordinateRing k H Γ))
        (AlgHom.id k H) (Algebra.ofId k (k ⊗[k] H) c) := fun c => by
    rw [AlgHom.commutes, Algebra.ofId_apply, AlgHom.commutes]
  have hV : ∀ (c : k) (v : V.carrier), V.coact (c • v) =
      tensorSMul (Algebra.ofId k (k ⊗[k] H) c) (V.coact v) := fun c v => by
    rw [tensorSMul_algebraMap, map_smul]
  { rep :=
      { carrier := HomCoordinateRing k H Γ ⊗[k] V.carrier
        coact := diagonalCoact (Algebra.ofId k (k ⊗[k] H)) (conjugation k H Γ) V.coact hB hV
        coassoc := LinearMap.ext fun m => diagonalCoact_coassoc _ _ _ hB hV conjugation_coassoc
          V.coassoc_apply m
        counit := LinearMap.ext fun m => diagonalCoact_counit _ _ _ hB hV conjugation_counit
          V.counit_apply m }
    module := inferInstanceAs (Module (HomCoordinateRing k H Γ)
      (HomCoordinateRing k H Γ ⊗[k] V.carrier))
    isScalarTower := inferInstanceAs (IsScalarTower k (HomCoordinateRing k H Γ)
      (HomCoordinateRing k H Γ ⊗[k] V.carrier))
    coact_smul := diagonalCoact_smul _ _ _ hB hV }

/-- A map of representations to an equivariant module extends uniquely to the free equivariant
module. -/
theorem existsUnique_hom_free (V : Comod.{u, u, u} k H) (M : EquivariantModule k H Γ)
    (φ : V ⟶ M.rep) : ∃! f : free V ⟶ M, ∀ v : V.carrier,
      f.1 ((1 : HomCoordinateRing k H Γ) ⊗ₜ[k] v) = Comod.Hom.toLinearMap φ v := by
  let F : HomCoordinateRing k H Γ ⊗[k] V.carrier →ₗ[HomCoordinateRing k H Γ] M.rep.carrier :=
    (Comod.Hom.toLinearMap φ).liftBaseChange (HomCoordinateRing k H Γ)
  have hF : F.restrictScalars k ∘ₗ inclusion k k (HomCoordinateRing k H Γ) V.carrier =
      Comod.Hom.toLinearMap φ := LinearMap.ext fun v => by simp [F]
  have hF' : M.rep.coact ∘ₗ F.restrictScalars k =
      (F.restrictScalars k).rTensor H ∘ₗ (free V : EquivariantModule k H Γ).rep.coact :=
    TensorProduct.ext' fun f v => by
      change M.rep.coact (F (f ⊗ₜ v)) = (F.restrictScalars k).rTensor H (tensorSMul
        (conjugation k H Γ f) ((inclusion k k (HomCoordinateRing k H Γ) V.carrier).rTensor H
          (V.coact v)))
      rw [rTensor_tensorSMul (AlgHom.id k _) (F.restrictScalars k) F.map_smul,
        Algebra.TensorProduct.map_id, AlgHom.id_apply, ← LinearMap.rTensor_comp_apply, hF,
        ← Comod.Hom.comm_apply, ← M.coact_smul]
      simp [F]
  refine ⟨⟨F, LinearMap.congr_fun hF'⟩, LinearMap.congr_fun hF, fun f hf => ?_⟩
  refine Subtype.ext (TensorProduct.AlgebraTensorModule.ext fun a v => ?_)
  have h₁ : (a ⊗ₜ[k] v : HomCoordinateRing k H Γ ⊗[k] V.carrier) = a • (1 ⊗ₜ[k] v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h₂ : a • Comod.Hom.toLinearMap φ v = F (a ⊗ₜ v) := by simp [F]
  exact (congrArg f.1 h₁).trans <| (f.1.map_smul a _).trans <|
    (congrArg (fun m : M.rep.carrier => a • m) (hf v)).trans h₂

end Free

section Points

/-- The action of a point `g` of the group scheme on the functions on the representation variety:
the function `f` goes to the function `ρ ↦ f (g⁻¹ ρ g)`. -/
def twist (g : Points k H k) : HomCoordinateRing k H Γ →ₐ[k] HomCoordinateRing k H Γ :=
  (Algebra.TensorProduct.lift (AlgHom.id k _) ((Algebra.ofId k _).comp g.hom)
    fun _ _ => Commute.all _ _).comp (conjugation k H Γ)

/-- The values of the translate of a function. -/
theorem eval_twist (g : Points k H k) (ρ : Γ →* Points k H k) (f : HomCoordinateRing k H Γ) :
    HomCoordinateRing.eval ρ (twist g f) =
      HomCoordinateRing.eval ((MulAut.conj g⁻¹).toMonoidHom.comp ρ) f := by
  rw [← lift_conjugation]
  refine AlgHom.congr_fun (φ₁ := (HomCoordinateRing.eval ρ).comp (Algebra.TensorProduct.lift
    (AlgHom.id k _) ((Algebra.ofId k _).comp g.hom) fun _ _ => Commute.all _ _)) ?_ _
  exact Algebra.TensorProduct.ext (AlgHom.ext fun a => by simp) (AlgHom.ext fun h => by simp)

/-- The action of a point of the group scheme on the universal homomorphism. -/
theorem map_twist_universal (g : Points k H k) (γ : Γ) :
    Points.map (twist g) (HomCoordinateRing.universal γ) =
      (Points.map (Algebra.ofId k (HomCoordinateRing k H Γ)) g)⁻¹ *
        HomCoordinateRing.universal γ *
          Points.map (Algebra.ofId k (HomCoordinateRing k H Γ)) g := by
  let e : HomCoordinateRing k H Γ ⊗[k] H →ₐ[k] HomCoordinateRing k H Γ :=
    Algebra.TensorProduct.lift (AlgHom.id k _) ((Algebra.ofId k _).comp g.hom)
      fun _ _ => Commute.all _ _
  have h₁ : Points.map e (Points.of Algebra.TensorProduct.includeRight) =
      Points.map (Algebra.ofId k (HomCoordinateRing k H Γ)) g :=
    Points.ext fun h => by simp [e]
  have h₂ : Points.map e (Points.map Algebra.TensorProduct.includeLeft
      (HomCoordinateRing.universal γ)) = HomCoordinateRing.universal γ :=
    Points.ext fun h => by simp [e]
  rw [twist, Points.map_comp, map_conjugation_universal, map_mul, map_mul, map_inv, h₁, h₂]

/-- The inverse of a point of the group scheme acts by the inverse. -/
theorem twist_twist_inv (g : Points k H k) (f : HomCoordinateRing k H Γ) :
    twist g (twist g⁻¹ f) = f := by
  refine AlgHom.congr_fun (φ₁ := (twist g).comp (twist g⁻¹)) (φ₂ := AlgHom.id k _)
    (HomCoordinateRing.algHom_ext fun γ => ?_) f
  rw [Points.map_comp, map_twist_universal, map_mul, map_mul, map_twist_universal, map_inv,
    ← Points.map_comp, Subsingleton.elim ((twist g).comp (Algebra.ofId k _)) (Algebra.ofId k _),
    map_inv, Points.map_id]
  group

/-- The action of a point of the group scheme sends the product of a function and an element to the
product of their images. -/
theorem act_smul (M : EquivariantModule k H Γ) (g : Points k H k) (f : HomCoordinateRing k H Γ)
    (m : M.rep.carrier) :
    TensorProduct.rid k _ (g.hom.toLinearMap.lTensor _ (M.rep.coact (f • m))) =
      twist g f • TensorProduct.rid k _ (g.hom.toLinearMap.lTensor _ (M.rep.coact m)) := by
  rw [M.coact_smul, twist, AlgHom.comp_apply]
  induction M.rep.coact m using TensorProduct.induction_on with
  | zero => simp
  | tmul n a =>
    induction conjugation k H Γ f using TensorProduct.induction_on with
    | zero => simp
    | tmul f h =>
      simp [mul_smul, smul_comm f, algebraMap_smul]
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', add_smul]
  | add z w hz hw => simp only [map_add, hz, hw, smul_add]

/-- If an element of an equivariant module is supported at a homomorphism `ρ`, then its image under
a point `g` of the group scheme is supported at the conjugate `g ρ g⁻¹`. -/
theorem smul_act (M : EquivariantModule k H Γ) (ρ : Γ →* Points k H k) (g : Points k H k)
    (m : M.rep.carrier) (hm : ∀ f, f • m = HomCoordinateRing.eval ρ f • m)
    (f : HomCoordinateRing k H Γ) :
    f • TensorProduct.rid k _ (g.hom.toLinearMap.lTensor _ (M.rep.coact m)) =
      HomCoordinateRing.eval ((MulAut.conj g).toMonoidHom.comp ρ) f •
        TensorProduct.rid k _ (g.hom.toLinearMap.lTensor _ (M.rep.coact m)) := by
  have h := act_smul M g (twist g⁻¹ f) m
  rw [twist_twist_inv, hm, eval_twist, inv_inv, map_smul, map_smul, map_smul] at h
  exact h.symm

/-- If a nonzero invariant element of an equivariant module is supported at a homomorphism `ρ`, then
the points of the group scheme commute with the values of `ρ`. -/
theorem conj_eq_self (M : EquivariantModule k H Γ) (ρ : Γ →* Points k H k) {m : M.rep.carrier}
    (h₀ : m ≠ 0) (h₁ : M.rep.coact m = m ⊗ₜ[k] (1 : H))
    (hm : ∀ f, f • m = HomCoordinateRing.eval ρ f • m) (g : Points k H k) (γ : Γ) :
    g * ρ γ * g⁻¹ = ρ γ := by
  have h := smul_act M ρ g m hm
  rw [h₁, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one, TensorProduct.rid_tmul,
    one_smul] at h
  have h₂ : HomCoordinateRing.eval ((MulAut.conj g).toMonoidHom.comp ρ) =
      HomCoordinateRing.eval ρ :=
    AlgHom.ext fun f => smul_left_injective k h₀ ((h f).symm.trans (hm f))
  have h₃ := congrArg (fun φ => Points.map φ (HomCoordinateRing.universal γ)) h₂
  simpa using h₃

/-- The functions on the representation variety need not act equivariantly on a module: for the
integers and the constant group scheme of the symmetric group on three letters, there is no
equivariant module with a nonzero invariant element that is supported at a transposition. -/
theorem exists_not_exists : ∃ (H : Type) (_ : CommRing H) (_ : HopfAlgebra ℚ H)
    (ρ : Multiplicative ℤ →* Points ℚ H ℚ),
    ¬ ∃ (M : EquivariantModule ℚ H (Multiplicative ℤ)) (m : M.rep.carrier),
      m ≠ 0 ∧ M.rep.coact m = m ⊗ₜ[ℚ] (1 : H) ∧ ∀ f, f • m = HomCoordinateRing.eval ρ f • m := by
  let _ := Hadic.FunctionMonoid.hopfAlgebra ℚ (Equiv.Perm (Fin 3))
  refine ⟨Equiv.Perm (Fin 3) → ℚ, inferInstance, Hadic.FunctionMonoid.hopfAlgebra ℚ _,
    zpowersHom _ (Points.evalPoint (Equiv.swap (0 : Fin 3) 1)), ?_⟩
  rintro ⟨M, m, h₀, h₁, hm⟩
  have h := conj_eq_self M _ h₀ h₁ hm (Points.evalPoint (Equiv.swap (1 : Fin 3) 2))
    (Multiplicative.ofAdd 1)
  rw [mul_inv_eq_iff_eq_mul, zpowersHom_apply, toAdd_ofAdd, zpow_one, Points.evalPoint_mul,
    Points.evalPoint_mul] at h
  exact absurd (Points.evalPoint_injective h) (by decide)

end Points

section Trivial

variable (k H Γ)

/-- The functor that forgets the action of the functions. -/
def forget : EquivariantModule k H Γ ⥤ Comod.{u, u, u} k H where
  obj M := M.rep
  map f := ⟨f.1.restrictScalars k, LinearMap.ext f.2⟩

/-- For the group with one element all functions on the representation variety are constant. -/
theorem surjective_algebraMap [Subsingleton Γ] :
    Function.Surjective (algebraMap k (HomCoordinateRing k H Γ)) := fun f => by
  have h : (Algebra.ofId k _).comp (HomCoordinateRing.eval (1 : Γ →* Points k H k)) =
      AlgHom.id k (HomCoordinateRing k H Γ) := HomCoordinateRing.algHom_ext fun γ => by
    rw [Subsingleton.elim γ 1, map_one, map_one, map_one]
  exact ⟨_, AlgHom.congr_fun h f⟩

/-- For the group with one element, equivariant modules are the representations of the group
scheme. -/
theorem isEquivalence_forget [Subsingleton Γ] : (forget k H Γ).IsEquivalence where
  faithful := ⟨fun {M N f g} h => Subtype.ext (LinearMap.ext fun m =>
    congrArg (fun χ => Comod.Hom.toLinearMap χ m) h)⟩
  full := ⟨fun {M N} (f : M.rep ⟶ N.rep) => ⟨⟨{ Comod.Hom.toLinearMap f with
    map_smul' := fun g m => by
      obtain ⟨c, rfl⟩ := surjective_algebraMap k H Γ g
      change Comod.Hom.toLinearMap f (algebraMap k _ c • m) =
        algebraMap k _ c • Comod.Hom.toLinearMap f m
      rw [algebraMap_smul, algebraMap_smul, map_smul] }, Comod.Hom.comm_apply f⟩, rfl⟩⟩
  essSurj := ⟨fun V => ⟨skyscraper V, ⟨Iso.refl V⟩⟩⟩

end Trivial

end

end Published5.EquivariantModule
