import Canon.GroupCohomology.Cocycle3OnProd
import Canon.Lemmas.TwistedQuantumDouble.Cocycle
import Canon.RingTheory.HopfAlgebra.YetterDrinfeld.DoubleModule
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Representations of the twisted quantum double of a finite group

For a field `k`, a finite group `G` and a normalized 3-cocycle `ω`, the twisted quantum double
`D^ω G` (`TwistedQuantumDouble`) is a quasi-triangular quasi-Hopf algebra, and its
finite-dimensional modules form a `k`-linear braided monoidal category.

## Main definition

The objects are those of `Canon.RingTheory.HopfAlgebra.YetterDrinfeld.DoubleModule`.

* `TwistedQuantumDouble.RepObj.bundle ω hω`: that category with all its structures, and
  `TwistedQuantumDouble.Rep ω hω`, the same as a type with instances. An object is a finite-dimensional vector space
  with an action of `D^ω G`; `D^ω G` acts on a tensor product through `comul`, the associator is
  the action of `associator` and the braiding is the action of `rMatrix` followed by the swap.

The laws are checked on homogeneous vectors: the elements `e (g, 1)` act as a complete family of
orthogonal idempotents, and on the vectors of degree `a` the element `e (g, x)` vanishes unless
`g = x a x⁻¹`.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct groupCohomology

noncomputable section

namespace TwistedQuantumDouble

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  (ω : G × G × G → kˣ) (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c))

namespace RepObj

variable {ω hω}

variable (X Y Z : RepObj ω hω)

/-- The action of the basis element `e (g, x)`. -/
def op (g x : G) : X →ₗ[k] X := X.ρ (e ω (g, x))

/-- The projection to the vectors of degree `g`: the action of `e (g, 1)`. -/
def proj (g : G) : X →ₗ[k] X := X.op g 1

/-- Two composable basis elements act as their product. -/
theorem op_op (g x h y : G) (v : X) :
    X.op g x (X.op h y v) =
      if g = x * h * x⁻¹ then (theta ω g x y : k) • X.op g (x * y) v else 0 := by
  rw [op, op, ← Module.End.mul_apply, ← X.map_mul]
  simp only [mul, Module.Basis.constr_basis]
  split_ifs
  · rw [map_smul]; rfl
  · rw [map_zero]; rfl

/-- The image of `e (g, x)` has degree `g`. -/
theorem proj_op (g x : G) (v : X) : X.proj g (X.op g x v) = X.op g x v := by
  rw [proj, op_op, if_pos (by group), theta_one_fst hω, Units.val_one, one_smul, one_mul]

/-- The projections are orthogonal idempotents. -/
theorem proj_proj (g h : G) (v : X) :
    X.proj g (X.proj h v) = if g = h then X.proj h v else 0 := by
  rw [proj, proj, op_op, theta_one_fst hω]
  simp only [Units.val_one, one_smul, one_mul, inv_one, mul_one]
  split_ifs with hgh
  · rw [hgh]
  · rfl

/-- The projections sum to the identity. -/
theorem sum_proj (v : X) : ∑ g : G, X.proj g v = v := by
  have h := LinearMap.congr_fun X.map_unit v
  rw [unit, map_sum, LinearMap.sum_apply] at h
  exact h

variable {X Y Z}

/-- On a vector of degree `a`, the projection to degree `g` is the identity or zero. -/
theorem proj_of_mem {a : G} {v : X} (hv : X.proj a v = v) (g : G) :
    X.proj g v = if g = a then v else 0 := by
  conv_lhs => rw [← hv]
  rw [proj_proj, hv]

/-- On a vector of degree `a`, `e (g, x)` vanishes unless `g = x a x⁻¹`. -/
theorem op_eq_zero {a g x : G} {v : X} (hv : X.proj a v = v) (h : g ≠ x * a * x⁻¹) :
    X.op g x v = 0 := by
  rw [← hv, proj, op_op, if_neg h]

/-- The vectors of each degree span: two linear maps that agree on them are equal. -/
theorem hom_ext_homogeneous {M : Type*} [AddCommGroup M] [Module k M] {f f' : X →ₗ[k] M}
    (h : ∀ a v, X.proj a v = v → f v = f' v) : f = f' := by
  ext v
  rw [← X.sum_proj v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => h a _ (by rw [proj_proj, if_pos rfl])

/-- Two linear maps on a tensor product that agree on the products of homogeneous vectors are
equal. -/
theorem tensor_ext {M : Type*} [AddCommGroup M] [Module k M] {f f' : X ⊗[k] Y →ₗ[k] M}
    (h : ∀ a b v w, X.proj a v = v → Y.proj b w = w → f (v ⊗ₜ w) = f' (v ⊗ₜ w)) : f = f' := by
  refine TensorProduct.ext' fun v w => ?_
  rw [← X.sum_proj v, ← Y.sum_proj w]
  simp only [sum_tmul, tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact h _ _ _ _ (by rw [proj_proj, if_pos rfl]) (by rw [proj_proj, if_pos rfl])

/-- Two linear maps on a left-bracketed triple tensor product that agree on the products of
homogeneous vectors are equal. -/
theorem tensor_ext₃ {M : Type*} [AddCommGroup M] [Module k M]
    {f f' : (X ⊗[k] Y) ⊗[k] Z →ₗ[k] M}
    (h : ∀ a b c v w z, X.proj a v = v → Y.proj b w = w → Z.proj c z = z →
      f ((v ⊗ₜ w) ⊗ₜ z) = f' ((v ⊗ₜ w) ⊗ₜ z)) : f = f' := by
  refine TensorProduct.ext_threefold fun v w z => ?_
  rw [← X.sum_proj v, ← Y.sum_proj w, ← Z.sum_proj z]
  simp only [sum_tmul, tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun a _ => ?_
  exact h _ _ _ _ _ _ (by rw [proj_proj, if_pos rfl]) (by rw [proj_proj, if_pos rfl])
    (by rw [proj_proj, if_pos rfl])

/-- Two linear maps on a left-bracketed fourfold tensor product that agree on the products of
homogeneous vectors are equal. -/
theorem tensor_ext₄ {W : RepObj ω hω} {M : Type*} [AddCommGroup M] [Module k M]
    {f f' : ((W ⊗[k] X) ⊗[k] Y) ⊗[k] Z →ₗ[k] M}
    (h : ∀ a b c d u v w z, W.proj a u = u → X.proj b v = v → Y.proj c w = w → Z.proj d z = z →
      f (((u ⊗ₜ v) ⊗ₜ w) ⊗ₜ z) = f' (((u ⊗ₜ v) ⊗ₜ w) ⊗ₜ z)) : f = f' := by
  refine TensorProduct.ext' fun t z => ?_
  rw [← Z.sum_proj z]
  simp only [tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  exact LinearMap.congr_fun
    (tensor_ext₃ (f := f ∘ₗ (TensorProduct.mk k _ Z).flip (Z.proj d z))
      (f' := f' ∘ₗ (TensorProduct.mk k _ Z).flip (Z.proj d z)) fun a b c u v w hu hv hw =>
      h a b c d u v w _ hu hv hw (by rw [proj_proj, if_pos rfl])) t

/-! ### Morphisms -/

variable (X Y Z)

/-- The intertwiners: the linear maps that commute with the action. -/
def intertwiners : Submodule k (X →ₗ[k] Y) where
  carrier := {f | ∀ a, f ∘ₗ X.ρ a = Y.ρ a ∘ₗ f}
  add_mem' {f g} hf hg a := by rw [LinearMap.add_comp, LinearMap.comp_add, hf a, hg a]
  zero_mem' a := by rw [LinearMap.zero_comp, LinearMap.comp_zero]
  smul_mem' c f hf a := by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf a]

instance instCategory : Category.{u} (RepObj ω hω) where
  Hom X Y := intertwiners X Y
  id X := ⟨LinearMap.id, fun a => by rw [LinearMap.id_comp, LinearMap.comp_id]⟩
  comp f g := ⟨g.1 ∘ₗ f.1, fun a => by
    rw [LinearMap.comp_assoc, f.2 a, ← LinearMap.comp_assoc, g.2 a, LinearMap.comp_assoc]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance instAddCommGroupHom : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (intertwiners X Y))

instance instModuleHom : Module k (X ⟶ Y) :=
  inferInstanceAs (Module k (intertwiners X Y))

instance instPreadditive : Preadditive (RepObj ω hω) where
  homGroup := instAddCommGroupHom
  add_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (LinearMap.add_comp _ _ _)

instance instLinear : Linear k (RepObj ω hω) where
  homModule := instModuleHom
  smul_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (LinearMap.smul_comp _ _ _)

variable {X Y Z}

/-- A morphism commutes with the action of basis elements. -/
theorem map_op (f : X ⟶ Y) (g x : G) (v : X) : f.1 (X.op g x v) = Y.op g x (f.1 v) :=
  LinearMap.congr_fun (f.2 (e ω (g, x))) v

/-- A linear map that commutes with the basis elements is a morphism. -/
theorem mem_intertwiners {f : X →ₗ[k] Y} (h : ∀ g x v, f (X.op g x v) = Y.op g x (f v)) :
    f ∈ intertwiners X Y := by
  intro a
  have ha : a ∈ Submodule.span k (Set.range (e ω)) := (e ω).mem_span a
  induction ha using Submodule.span_induction with
  | mem _ hx => obtain ⟨⟨g, x⟩, rfl⟩ := hx; exact LinearMap.ext (h g x)
  | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | add _ _ _ _ h₁ h₂ => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, h₁, h₂]
  | smul c _ _ h₁ => simp only [map_smul, LinearMap.comp_smul, LinearMap.smul_comp, h₁]

/-- The isomorphism of an equivariant linear equivalence. -/
def isoMk (f : X ≃ₗ[k] Y) (h : ∀ g x v, f (X.op g x v) = Y.op g x (f v)) : X ≅ Y where
  hom := ⟨f.toLinearMap, mem_intertwiners h⟩
  inv := ⟨f.symm.toLinearMap, mem_intertwiners fun g x v => f.injective (by
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, h])⟩
  hom_inv_id := Subtype.ext (LinearMap.ext f.symm_apply_apply)
  inv_hom_id := Subtype.ext (LinearMap.ext f.apply_symm_apply)

/-! ### Tensor products -/

variable (X Y Z)

/-- The action of an element of `D^ω G ⊗ D^ω G` on a tensor product. -/
def act₂ : TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω →ₗ[k]
    Module.End k (X ⊗[k] Y) :=
  homTensorHomMap (RingHom.id k) X Y X Y ∘ₗ TensorProduct.map X.ρ Y.ρ

/-- The action of an element of `D^ω G ⊗ (D^ω G ⊗ D^ω G)` on a triple tensor product. -/
def act₃ : TwistedQuantumDouble k G ω ⊗[k]
      (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω) →ₗ[k]
    Module.End k (X ⊗[k] (Y ⊗[k] Z)) :=
  homTensorHomMap (RingHom.id k) X (Y ⊗[k] Z) X (Y ⊗[k] Z) ∘ₗ
    TensorProduct.map X.ρ (act₂ Y Z)

/-- The action on a tensor product through the coproduct. -/
def tensorρ : TwistedQuantumDouble k G ω →ₗ[k] Module.End k (X ⊗[k] Y) :=
  act₂ X Y ∘ₗ comul ω

variable {X Y Z}

/-- The coproduct of `e (g, x)` on two vectors. -/
theorem tensorρ_e_tmul (g x : G) (v : X) (w : Y) :
    tensorρ X Y (e ω (g, x)) (v ⊗ₜ w) =
      ∑ h : G, (gamma ω x h (h⁻¹ * g) : k) • (X.op h x v ⊗ₜ Y.op (h⁻¹ * g) x w) := by
  simp [tensorρ, comul, act₂, op, map_sum, map_smul, LinearMap.sum_apply]

/-- The coproduct of `e (g, x)` on two homogeneous vectors has one term. -/
theorem tensorρ_e_of_mem {a b : G} {v : X} {w : Y} (hv : X.proj a v = v) (hw : Y.proj b w = w)
    (g x : G) : tensorρ X Y (e ω (g, x)) (v ⊗ₜ w) =
      if g = x * (a * b) * x⁻¹ then (gamma ω x (x * a * x⁻¹) (x * b * x⁻¹) : k) •
        (X.op (x * a * x⁻¹) x v ⊗ₜ Y.op (x * b * x⁻¹) x w) else 0 := by
  rw [tensorρ_e_tmul, Finset.sum_eq_single (x * a * x⁻¹)]
  · split_ifs with hg
    · rw [show (x * a * x⁻¹)⁻¹ * g = x * b * x⁻¹ by rw [hg]; group]
    · rw [op_eq_zero hw (g := (x * a * x⁻¹)⁻¹ * g) (fun e => hg ?_), tmul_zero, smul_zero]
      rw [inv_mul_eq_iff_eq_mul] at e
      rw [e]; group
  · intro h _ hh
    rw [op_eq_zero hv hh, zero_tmul, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The action through the coproduct respects the product. -/
theorem tensorρ_mul (s t : TwistedQuantumDouble k G ω) :
    tensorρ X Y (mul ω s t) = tensorρ X Y s * tensorρ X Y t := by
  refine LinearMap.congr_fun (LinearMap.congr_fun (?_ :
    (mul ω).compr₂ (tensorρ X Y) =
      (LinearMap.mul k (Module.End k (X ⊗[k] Y))).compl₁₂ (tensorρ X Y) (tensorρ X Y)) s) t
  refine (e ω).ext fun p => (e ω).ext fun q => tensor_ext fun a b v w hv hw => ?_
  obtain ⟨g, x⟩ := p
  obtain ⟨h, y⟩ := q
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    Module.End.mul_apply, mul, Module.Basis.constr_basis]
  rw [tensorρ_e_of_mem hv hw h y]
  by_cases hh : h = y * (a * b) * y⁻¹
  · have hv' := proj_op X (y * a * y⁻¹) y v
    have hw' := proj_op Y (y * b * y⁻¹) y w
    rw [if_pos hh, map_smul, tensorρ_e_of_mem hv' hw' g x]
    have hprod : y * a * y⁻¹ * (y * b * y⁻¹) = h := by rw [hh]; group
    rw [hprod]
    by_cases hg : g = x * h * x⁻¹
    · have hg' : g = x * y * (a * b) * (x * y)⁻¹ := by rw [hg, hh]; group
      rw [if_pos hg, if_pos hg, map_smul, LinearMap.smul_apply, tensorρ_e_of_mem hv hw,
        if_pos hg', op_op, if_pos rfl, op_op, if_pos rfl]
      rw [show x * y * a * (x * y)⁻¹ = x * (y * a * y⁻¹) * x⁻¹ by group,
        show x * y * b * (x * y)⁻¹ = x * (y * b * y⁻¹) * x⁻¹ by group]
      have key := congrArg Units.val (gamma_gamma_theta hω x y a b)
      simp only [Units.val_mul, show x * (y * a * y⁻¹) * x⁻¹ * (x * (y * b * y⁻¹) * x⁻¹) = g by
        rw [hg, hh]; group] at key
      simp only [smul_tmul', tmul_smul, smul_smul]
      rw [← key]
      congr 2
      ring
    · rw [if_neg hg, if_neg hg, map_zero, LinearMap.zero_apply, smul_zero]
  · rw [if_neg hh, map_zero]
    by_cases hg : g = x * h * x⁻¹
    · rw [if_pos hg, map_smul, LinearMap.smul_apply, tensorρ_e_of_mem hv hw,
        if_neg (fun e => hh ?_), smul_zero]
      rw [hg] at e
      calc h = x⁻¹ * (x * h * x⁻¹) * x := by group
        _ = _ := by rw [e]; group
    · rw [if_neg hg, map_zero]; rfl

/-- The unit acts as the identity through the coproduct. -/
theorem tensorρ_unit : tensorρ X Y (unit ω) = 1 := by
  refine tensor_ext fun a b v w hv hw => ?_
  rw [unit, map_sum, LinearMap.sum_apply, Finset.sum_eq_single (a * b)]
  · rw [tensorρ_e_of_mem hv hw, if_pos (by group), gamma_one_point hω]
    simp only [one_mul, inv_one, mul_one, Units.val_one, one_smul]
    change X.proj a v ⊗ₜ[k] Y.proj b w = v ⊗ₜ w
    rw [hv, hw]
  · intro g _ hg
    rw [tensorρ_e_of_mem hv hw, if_neg (by simpa using hg)]
  · intro h; exact absurd (Finset.mem_univ _) h

variable (X Y) in
/-- The tensor product of two representations, with the action through the coproduct. -/
@[reducible]
def tensor : RepObj ω hω where
  carrier := X ⊗[k] Y
  ρ := tensorρ X Y
  map_mul := tensorρ_mul
  map_unit := tensorρ_unit

/-- The action of a basis element on a tensor product of homogeneous vectors. -/
theorem op_tensor_tmul {a b : G} {v : X} {w : Y} (hv : X.proj a v = v) (hw : Y.proj b w = w)
    (g x : G) : (X.tensor Y).op g x (v ⊗ₜ w) =
      if g = x * (a * b) * x⁻¹ then (gamma ω x (x * a * x⁻¹) (x * b * x⁻¹) : k) •
        (X.op (x * a * x⁻¹) x v ⊗ₜ Y.op (x * b * x⁻¹) x w) else 0 :=
  tensorρ_e_of_mem hv hw g x

/-- The product of vectors of degrees `a` and `b` has degree `a * b`. -/
theorem proj_tensor {a b : G} {v : X} {w : Y} (hv : X.proj a v = v) (hw : Y.proj b w = w) :
    (X.tensor Y).proj (a * b) (v ⊗ₜ w) = v ⊗ₜ w := by
  rw [proj, op_tensor_tmul hv hw, if_pos (by group), gamma_one_point hω]
  simp only [one_mul, inv_one, mul_one, Units.val_one, one_smul]
  change X.proj a v ⊗ₜ[k] Y.proj b w = v ⊗ₜ w
  rw [hv, hw]

/-- A tensor product of intertwiners commutes with the action through the coproduct. -/
theorem map_mem_intertwiners {X₁ Y₁ X₂ Y₂ : RepObj ω hω} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    TensorProduct.map f.1 g.1 ∈ intertwiners (X₁.tensor X₂) (Y₁.tensor Y₂) :=
  mem_intertwiners fun h x => LinearMap.congr_fun (
    (TensorProduct.ext' fun v w => by
      change TensorProduct.map f.1 g.1 (tensorρ X₁ X₂ (e ω (h, x)) (v ⊗ₜ w)) =
        tensorρ Y₁ Y₂ (e ω (h, x)) (f.1 v ⊗ₜ g.1 w)
      simp only [tensorρ_e_tmul, map_sum, map_smul, TensorProduct.map_tmul, map_op]) :
    TensorProduct.map f.1 g.1 ∘ₗ (X₁.tensor X₂).op h x =
      (Y₁.tensor Y₂).op h x ∘ₗ TensorProduct.map f.1 g.1)

/-- The tensor product of two morphisms. -/
def tensorHom {X₁ Y₁ X₂ Y₂ : RepObj ω hω} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    X₁.tensor X₂ ⟶ Y₁.tensor Y₂ :=
  ⟨TensorProduct.map f.1 g.1, map_mem_intertwiners f g⟩

omit [Fintype G] in
/-- The counit on a basis element. -/
theorem counit_basis (p : G × G) : counit ω (e ω p) = if p.1 = 1 then 1 else 0 := by
  simp only [counit, Module.Basis.constr_basis]

omit [Fintype G] in
include hω in
/-- The action through the counit respects the product. -/
theorem counit_mul (s t : TwistedQuantumDouble k G ω) :
    LinearMap.lsmul k k (counit ω (mul ω s t)) =
      LinearMap.lsmul k k (counit ω s) * LinearMap.lsmul k k (counit ω t) := by
  refine LinearMap.congr_fun (LinearMap.congr_fun (?_ :
    (mul ω).compr₂ ((LinearMap.lsmul k k) ∘ₗ counit ω) =
      (LinearMap.mul k (Module.End k k)).compl₁₂ ((LinearMap.lsmul k k) ∘ₗ counit ω)
        ((LinearMap.lsmul k k) ∘ₗ counit ω)) s) t
  refine (e ω).ext fun p => (e ω).ext fun q => LinearMap.ext fun c => ?_
  obtain ⟨g, x⟩ := p
  obtain ⟨h, y⟩ := q
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    Module.End.mul_apply, LinearMap.comp_apply, mul, Module.Basis.constr_basis,
    LinearMap.lsmul_apply, counit_basis, smul_eq_mul]
  by_cases hh : h = 1
  · subst hh
    by_cases hg : g = 1
    · subst hg
      rw [if_pos (by group), map_smul, counit_basis]
      simp [theta_one_base hω]
    · rw [if_neg (fun h' => hg (by rw [h']; group)), map_zero, if_neg hg]
      simp
  · by_cases hg : g = x * h * x⁻¹
    · have hne : g ≠ 1 := fun h' => hh (by rw [h'] at hg; simpa using hg.symm)
      rw [if_pos hg, map_smul, counit_basis, if_neg hne, if_neg hh]
      simp
    · rw [if_neg hg, map_zero, if_neg hh]
      simp

/-- The unit acts as the identity through the counit. -/
theorem counit_unit : LinearMap.lsmul k k (counit ω (unit ω)) = 1 := by
  ext
  simp [unit, map_sum, counit_basis]

variable (ω hω) in
/-- The trivial representation, the action through the counit. -/
@[reducible]
def trivial : RepObj ω hω where
  carrier := k
  ρ := (LinearMap.lsmul k k) ∘ₗ counit ω
  map_mul := counit_mul (hω := hω)
  map_unit := counit_unit

/-- The action of a basis element on the trivial representation. -/
theorem op_trivial (g x : G) (c : k) :
    (trivial ω hω).op g x c = if g = 1 then c else (0 : k) := by
  change counit ω (e ω (g, x)) * c = _
  rw [counit_basis]
  split_ifs <;> simp

/-- A vector of the trivial representation has degree `1`. -/
theorem proj_trivial (c : k) : (trivial ω hω).proj 1 c = c := by
  rw [proj, op_trivial, if_pos rfl]

/-! ### The associator -/

variable (ω) in
/-- The inverse of the associator, `∑ ω (g, h, l) e (g, 1) ⊗ e (h, 1) ⊗ e (l, 1)`. -/
def associatorInvElem : TwistedQuantumDouble k G ω ⊗[k]
    (TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω) :=
  ∑ g : G, ∑ h : G, ∑ l : G,
    (ω (g, h, l) : k) • (e ω (g, 1) ⊗ₜ (e ω (h, 1) ⊗ₜ e ω (l, 1)))

/-- A combination of the triples of idempotents acts on homogeneous vectors as its
coefficient. -/
theorem act₃_diag {a b c : G} {v : X} {w : Y} {z : Z} (hv : X.proj a v = v)
    (hw : Y.proj b w = w) (hz : Z.proj c z = z) (s : G → G → G → k) :
    act₃ X Y Z (∑ g : G, ∑ h : G, ∑ l : G,
        s g h l • (e ω (g, 1) ⊗ₜ (e ω (h, 1) ⊗ₜ e ω (l, 1)))) (v ⊗ₜ (w ⊗ₜ z)) =
      s a b c • (v ⊗ₜ (w ⊗ₜ z)) := by
  have hX : ∀ g, X.ρ (e ω (g, 1)) v = if g = a then v else 0 := proj_of_mem hv
  have hY : ∀ g, Y.ρ (e ω (g, 1)) w = if g = b then w else 0 := proj_of_mem hw
  have hZ : ∀ g, Z.ρ (e ω (g, 1)) z = if g = c then z else 0 := proj_of_mem hz
  simp [act₃, act₂, map_sum, map_smul, LinearMap.sum_apply, hX, hY, hZ, ite_tmul, tmul_ite,
    smul_ite, Finset.sum_ite_eq']

/-- Two linear maps on a right-bracketed triple tensor product that agree on the products of
homogeneous vectors are equal. -/
theorem tensor_ext₃' {M : Type*} [AddCommGroup M] [Module k M]
    {f f' : X ⊗[k] (Y ⊗[k] Z) →ₗ[k] M}
    (h : ∀ a b c v w z, X.proj a v = v → Y.proj b w = w → Z.proj c z = z →
      f (v ⊗ₜ (w ⊗ₜ z)) = f' (v ⊗ₜ (w ⊗ₜ z))) : f = f' :=
  LinearMap.cancel_right (TensorProduct.assoc k X Y Z).surjective |>.1
    (tensor_ext₃ fun a b c v w z hv hw hz => h a b c v w z hv hw hz)

/-- The associator and its inverse element act as inverse maps. -/
theorem act₃_associator_inverse :
    act₃ X Y Z (associator ω) ∘ₗ act₃ X Y Z (associatorInvElem ω) = LinearMap.id ∧
      act₃ X Y Z (associatorInvElem ω) ∘ₗ act₃ X Y Z (associator ω) = LinearMap.id := by
  constructor <;> refine tensor_ext₃' fun a b c v w z hv hw hz => ?_ <;>
    simp only [LinearMap.comp_apply, LinearMap.id_apply, associator, associatorInvElem,
      act₃_diag hv hw hz, map_smul, smul_smul, Units.mul_inv, Units.inv_mul, one_smul]

variable (X Y Z) in
/-- The associativity isomorphism of vector spaces followed by the action of the associator. -/
def associatorEquiv : (X ⊗[k] Y) ⊗[k] Z ≃ₗ[k] X ⊗[k] (Y ⊗[k] Z) :=
  (TensorProduct.assoc k X Y Z).trans
    (LinearMap.GeneralLinearGroup.toLinearEquiv
      ⟨act₃ X Y Z (associator ω), act₃ X Y Z (associatorInvElem ω),
        act₃_associator_inverse.1, act₃_associator_inverse.2⟩)

/-- The associator on homogeneous vectors is the scalar `ω (a, b, c)⁻¹`. -/
theorem associatorEquiv_tmul {a b c : G} {v : X} {w : Y} {z : Z} (hv : X.proj a v = v)
    (hw : Y.proj b w = w) (hz : Z.proj c z = z) :
    associatorEquiv X Y Z ((v ⊗ₜ w) ⊗ₜ z) =
      (((ω (a, b, c))⁻¹ : kˣ) : k) • (v ⊗ₜ (w ⊗ₜ z)) := by
  simp only [associatorEquiv, LinearEquiv.trans_apply, TensorProduct.assoc_tmul]
  exact act₃_diag hv hw hz _

/-- The inverse associator on homogeneous vectors is the scalar `ω (a, b, c)`. -/
theorem associatorEquiv_symm_tmul {a b c : G} {v : X} {w : Y} {z : Z} (hv : X.proj a v = v)
    (hw : Y.proj b w = w) (hz : Z.proj c z = z) :
    (associatorEquiv X Y Z).symm (v ⊗ₜ (w ⊗ₜ z)) = (ω (a, b, c) : k) • ((v ⊗ₜ w) ⊗ₜ z) := by
  rw [LinearEquiv.symm_apply_eq, map_smul, associatorEquiv_tmul hv hw hz, smul_smul,
    Units.mul_inv, one_smul]

/-- The associator commutes with the action. -/
theorem associatorEquiv_op (g x : G) (t : (X ⊗[k] Y) ⊗[k] Z) :
    associatorEquiv X Y Z (((X.tensor Y).tensor Z).op g x t) =
      (X.tensor (Y.tensor Z)).op g x (associatorEquiv X Y Z t) :=
  LinearMap.congr_fun ((tensor_ext₃ fun a b c v w z hv hw hz => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [op_tensor_tmul (proj_tensor hv hw) hz, associatorEquiv_tmul hv hw hz, map_smul,
        op_tensor_tmul hv (proj_tensor hw hz)]
      by_cases hg : g = x * (a * b * c) * x⁻¹
      · rw [if_pos hg, if_pos (by rw [hg]; group), op_tensor_tmul hv hw, if_pos rfl,
          op_tensor_tmul hw hz, if_pos rfl]
        simp only [← smul_tmul', tmul_smul, map_smul]
        rw [associatorEquiv_tmul (proj_op _ _ _ _) (proj_op _ _ _ _) (proj_op _ _ _ _)]
        simp only [smul_smul]
        have key := gamma_gamma_omega hω x a b c
        rw [show x * (a * b) * x⁻¹ = x * a * x⁻¹ * (x * b * x⁻¹) by group,
          show x * (b * c) * x⁻¹ = x * b * x⁻¹ * (x * c * x⁻¹) by group]
        congr 1
        simp only [← Units.val_mul]
        congr 1
        apply Additive.ofMul.injective
        replace key := congrArg Additive.ofMul key
        simp only [ofMul_mul, ofMul_inv] at key ⊢
        linear_combination (norm := abel) key
      · rw [if_neg hg, if_neg (fun e => hg (by rw [e]; group)), map_zero, smul_zero]) :
      (associatorEquiv X Y Z).toLinearMap ∘ₗ ((X.tensor Y).tensor Z).op g x =
        (X.tensor (Y.tensor Z)).op g x ∘ₗ (associatorEquiv X Y Z).toLinearMap) t

variable (X Y Z) in
/-- The associator of representations. -/
def associatorIso : (X.tensor Y).tensor Z ≅ X.tensor (Y.tensor Z) :=
  isoMk (X := (X.tensor Y).tensor Z) (Y := X.tensor (Y.tensor Z)) (associatorEquiv X Y Z)
    associatorEquiv_op

/-- The left unit isomorphism of vector spaces commutes with the action. -/
theorem lid_op (g x : G) (t : k ⊗[k] X) :
    TensorProduct.lid k X (((trivial ω hω).tensor X).op g x t) =
      X.op g x (TensorProduct.lid k X t) :=
  LinearMap.congr_fun ((tensor_ext fun a b (c : k) w hc hw => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      have hc' : a = 1 ∨ c = 0 := by
        by_cases ha : a = 1
        · exact Or.inl ha
        · exact Or.inr (by rw [← hc, proj, op_trivial, if_neg ha])
      rcases hc' with rfl | rfl
      · rw [op_tensor_tmul hc hw]
        by_cases hg : g = x * b * x⁻¹
        · subst hg
          rw [if_pos (by group)]
          simp [gamma_one_fst hω, TensorProduct.lid_tmul]
          rw [op_trivial, if_pos rfl]
        · rw [if_neg (fun e => hg (by rw [e]; group)), map_zero]
          simp [op_eq_zero hw hg]
      · simp) :
      (TensorProduct.lid k X).toLinearMap ∘ₗ ((trivial ω hω).tensor X).op g x =
        X.op g x ∘ₗ (TensorProduct.lid k X).toLinearMap) t

variable (X) in
/-- The left unit isomorphism, that of vector spaces. -/
def leftUnitorIso : (trivial ω hω).tensor X ≅ X :=
  isoMk (X := (trivial ω hω).tensor X) (Y := X) (TensorProduct.lid k X)
    lid_op

/-- The right unit isomorphism of vector spaces commutes with the action. -/
theorem rid_op (g x : G) (t : X ⊗[k] k) :
    TensorProduct.rid k X ((X.tensor (trivial ω hω)).op g x t) =
      X.op g x (TensorProduct.rid k X t) :=
  LinearMap.congr_fun ((tensor_ext fun a b v (c : k) hv hc => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      have hc' : b = 1 ∨ c = 0 := by
        by_cases hb : b = 1
        · exact Or.inl hb
        · exact Or.inr (by rw [← hc, proj, op_trivial, if_neg hb])
      rcases hc' with rfl | rfl
      · rw [op_tensor_tmul hv hc]
        by_cases hg : g = x * a * x⁻¹
        · subst hg
          rw [if_pos (by group)]
          simp [gamma_one_snd hω, TensorProduct.rid_tmul]
          rw [op_trivial, if_pos rfl]
        · rw [if_neg (fun e => hg (by rw [e]; group)), map_zero]
          simp [op_eq_zero hv hg]
      · simp) :
      (TensorProduct.rid k X).toLinearMap ∘ₗ (X.tensor (trivial ω hω)).op g x =
        X.op g x ∘ₗ (TensorProduct.rid k X).toLinearMap) t

variable (X) in
/-- The right unit isomorphism, that of vector spaces. -/
def rightUnitorIso : X.tensor (trivial ω hω) ≅ X :=
  isoMk (X := X.tensor (trivial ω hω)) (Y := X) (TensorProduct.rid k X)
    rid_op

instance instMonoidalCategoryStruct : MonoidalCategoryStruct (RepObj ω hω) where
  tensorObj := tensor
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := trivial ω hω
  associator := associatorIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso

/-- A morphism maps a vector of degree `a` to one of degree `a`. -/
theorem proj_map (f : X ⟶ Y) {a : G} {v : X} (hv : X.proj a v = v) :
    Y.proj a (f.1 v) = f.1 v := by
  rw [proj, ← map_op, ← proj, hv]

/-- Tensor products of identities are identities. -/
theorem tensorHom_id_id (X Y : RepObj ω hω) :
    MonoidalCategoryStruct.tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (X.tensor Y) :=
  Subtype.ext TensorProduct.map_id

/-- The tensor product is functorial. -/
theorem tensorHom_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : RepObj ω hω} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) :=
  Subtype.ext (TensorProduct.map_comp g₁.1 g₂.1 f₁.1 f₂.1).symm

/-- The associator is natural. -/
theorem associatorIso_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : RepObj ω hω} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (associatorIso Y₁ Y₂ Y₃).hom =
      (associatorIso X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) :=
  Subtype.ext (tensor_ext₃
  fun a b c v w z hv hw hz => by
    change associatorEquiv _ _ _ ((f₁.1 v ⊗ₜ f₂.1 w) ⊗ₜ f₃.1 z) =
      TensorProduct.map f₁.1 (TensorProduct.map f₂.1 f₃.1)
        (associatorEquiv _ _ _ ((v ⊗ₜ w) ⊗ₜ z))
    rw [associatorEquiv_tmul (proj_map f₁ hv) (proj_map f₂ hw) (proj_map f₃ hz),
      associatorEquiv_tmul hv hw hz, map_smul]
    rfl)

/-- The pentagon. -/
theorem associatorIso_pentagon (W X Y Z : RepObj ω hω) :
    ((associatorIso W X Y).hom ⊗ₘ 𝟙 Z) ≫ (associatorIso W (X.tensor Y) Z).hom ≫
        (𝟙 W ⊗ₘ (associatorIso X Y Z).hom) =
      (associatorIso (W.tensor X) Y Z).hom ≫ (associatorIso W X (Y.tensor Z)).hom :=
  Subtype.ext (tensor_ext₄
  fun a b c d u v w z hu hv hw hz => by
    change TensorProduct.map LinearMap.id (associatorEquiv X Y Z).toLinearMap
        (associatorEquiv W (X.tensor Y) Z (TensorProduct.map (associatorEquiv W X Y).toLinearMap
          LinearMap.id (((u ⊗ₜ v) ⊗ₜ w) ⊗ₜ z))) =
      associatorEquiv W X (Y.tensor Z)
        (associatorEquiv (W.tensor X) Y Z (((u ⊗ₜ v) ⊗ₜ w) ⊗ₜ z))
    rw [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.id_apply,
      associatorEquiv_tmul hu hv hw, ← smul_tmul', map_smul,
      associatorEquiv_tmul hu (proj_tensor hv hw) hz, map_smul, map_smul,
      TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.id_apply,
      associatorEquiv_tmul hv hw hz, tmul_smul,
      associatorEquiv_tmul (proj_tensor hu hv) hw hz, map_smul,
      associatorEquiv_tmul hu hv (proj_tensor hw hz)]
    simp only [smul_smul, ← Units.val_mul, ← mul_inv]
    congr 1
    refine congrArg Units.val (inv_inj.mpr ?_)
    have h := congrArg Additive.ofMul (hω.1 a b c d)
    apply Additive.ofMul.injective
    simp only [ofMul_mul] at h ⊢
    linear_combination (norm := abel) -h)

/-- The triangle. -/
theorem associatorIso_triangle (X Y : RepObj ω hω) :
    (associatorIso X (trivial ω hω) Y).hom ≫ (𝟙 X ⊗ₘ (leftUnitorIso Y).hom) =
      (rightUnitorIso X).hom ⊗ₘ 𝟙 Y :=
  Subtype.ext (tensor_ext₃ fun a b c v (s : k) w hv hs hw => by
  change TensorProduct.map LinearMap.id (TensorProduct.lid k Y).toLinearMap
      (associatorEquiv X (trivial ω hω) Y ((v ⊗ₜ s) ⊗ₜ w)) =
    TensorProduct.map (TensorProduct.rid k X).toLinearMap LinearMap.id ((v ⊗ₜ s) ⊗ₜ w)
  change (trivial ω hω).proj b s = s at hs
  have hs' : b = 1 ∨ s = 0 := by
    by_cases hb : b = 1
    · exact Or.inl hb
    · exact Or.inr (by rw [← hs, proj, op_trivial, if_neg hb])
  rcases hs' with rfl | rfl
  · rw [associatorEquiv_tmul hv hs hw, omega_one_mid hω]
    simp [TensorProduct.smul_tmul']
  · simp)

instance instMonoidalCategory : MonoidalCategory (RepObj ω hω) :=
  MonoidalCategory.ofTensorHom (id_tensorHom_id := tensorHom_id_id)
    (id_tensorHom := fun _ _ _ _ => rfl) (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := tensorHom_comp)
    (associator_naturality := associatorIso_naturality)
    (leftUnitor_naturality := fun f => Subtype.ext (TensorProduct.ext' fun (c : k) v => by
      change TensorProduct.lid k _ (c ⊗ₜ f.1 v) = f.1 (TensorProduct.lid k _ (c ⊗ₜ v))
      simp))
    (rightUnitor_naturality := fun f => Subtype.ext (TensorProduct.ext' fun v (c : k) => by
      change TensorProduct.rid k _ (f.1 v ⊗ₜ c) = f.1 (TensorProduct.rid k _ (v ⊗ₜ c))
      simp))
    (pentagon := associatorIso_pentagon)
    (triangle := associatorIso_triangle)

instance instMonoidalPreadditive : MonoidalPreadditive (RepObj ω hω) where
  whiskerLeft_zero := Subtype.ext (TensorProduct.map_zero_right _)
  zero_whiskerRight := Subtype.ext (TensorProduct.map_zero_left _)
  whiskerLeft_add _ _ := Subtype.ext (TensorProduct.map_add_right _ _ _)
  add_whiskerRight _ _ := Subtype.ext (TensorProduct.map_add_left _ _ _)

instance instMonoidalLinear : MonoidalLinear k (RepObj ω hω) where
  whiskerLeft_smul _ _ _ _ _ := Subtype.ext (TensorProduct.map_smul_right _ _ _)
  smul_whiskerRight _ _ _ _ _ := Subtype.ext (TensorProduct.map_smul_left _ _ _)

/-! ### The braiding -/

variable (ω) in
/-- The inverse of the R-matrix,
`∑ θ_{g h g⁻¹} (g, g⁻¹)⁻¹ e (g, 1) ⊗ e (h, g⁻¹)`. -/
def rMatrixInvElem : TwistedQuantumDouble k G ω ⊗[k] TwistedQuantumDouble k G ω :=
  ∑ g : G, ∑ h : G,
    (((theta ω (g * h * g⁻¹) g g⁻¹)⁻¹ : kˣ) : k) • (e ω (g, 1) ⊗ₜ e ω (h, g⁻¹))

/-- The R-matrix on homogeneous vectors. -/
theorem act₂_rMatrix {a b : G} {v : X} {w : Y} (hv : X.proj a v = v) (hw : Y.proj b w = w) :
    act₂ X Y (rMatrix ω) (v ⊗ₜ w) = v ⊗ₜ Y.op (a * b * a⁻¹) a w := by
  have hX : ∀ g, X.ρ (e ω (g, 1)) v = if g = a then v else 0 := proj_of_mem hv
  simp only [rMatrix, act₂, map_sum, LinearMap.comp_apply, TensorProduct.map_tmul,
    TensorProduct.homTensorHomMap_apply, LinearMap.sum_apply, hX, ite_tmul]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single (a * b * a⁻¹), if_pos rfl]
  · rfl
  · intro h _ hh
    rw [if_pos rfl]
    exact (congrArg (v ⊗ₜ[k] ·) (op_eq_zero hw hh)).trans (tmul_zero _ _)
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro g _ hg
    exact Finset.sum_eq_zero fun h _ => if_neg hg
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The inverse R-matrix on homogeneous vectors. -/
theorem act₂_rMatrixInvElem {a b : G} {v : X} {w : Y} (hv : X.proj a v = v)
    (hw : Y.proj b w = w) : act₂ X Y (rMatrixInvElem ω) (v ⊗ₜ w) =
      (((theta ω b a a⁻¹)⁻¹ : kˣ) : k) • (v ⊗ₜ Y.op (a⁻¹ * b * a) a⁻¹ w) := by
  have hX : ∀ g, X.ρ (e ω (g, 1)) v = if g = a then v else 0 := proj_of_mem hv
  simp only [rMatrixInvElem, act₂, map_sum, map_smul, LinearMap.comp_apply,
    TensorProduct.map_tmul, TensorProduct.homTensorHomMap_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, hX, ite_tmul, smul_ite, smul_zero]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single (a⁻¹ * b * a), if_pos rfl,
    show a * (a⁻¹ * b * a) * a⁻¹ = b by group]
  · rfl
  · intro h _ hh
    rw [if_pos rfl]
    have h0 : Y.op h a⁻¹ w = 0 := op_eq_zero hw (by simpa using hh)
    exact (congrArg (fun t => _ • (v ⊗ₜ[k] t)) h0).trans (by rw [tmul_zero, smul_zero])
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro g _ hg
    exact Finset.sum_eq_zero fun h _ => if_neg hg
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The R-matrix and its inverse element act as inverse maps. -/
theorem act₂_rMatrix_inverse :
    act₂ X Y (rMatrix ω) ∘ₗ act₂ X Y (rMatrixInvElem ω) = LinearMap.id ∧
      act₂ X Y (rMatrixInvElem ω) ∘ₗ act₂ X Y (rMatrix ω) = LinearMap.id := by
  constructor <;> refine tensor_ext fun a b v w hv hw => ?_
  · rw [LinearMap.comp_apply, act₂_rMatrixInvElem hv hw, map_smul,
      act₂_rMatrix hv (proj_op Y _ _ _), op_op, if_pos rfl, mul_inv_cancel]
    rw [show a * (a⁻¹ * b * a) * a⁻¹ = b by group]
    change _ • (v ⊗ₜ[k] (_ • Y.proj b w)) = v ⊗ₜ w
    rw [hw, tmul_smul, smul_smul, Units.inv_mul, one_smul]
  · rw [LinearMap.comp_apply, act₂_rMatrix hv hw, act₂_rMatrixInvElem hv (proj_op Y _ _ _),
      op_op, if_pos (by group), inv_mul_cancel,
      show a⁻¹ * (a * b * a⁻¹) * a = b by group]
    change _ • (v ⊗ₜ[k] (_ • Y.proj b w)) = v ⊗ₜ w
    have h := theta_inv_comm hω (a * b * a⁻¹) a
    rw [show a⁻¹ * (a * b * a⁻¹) * a = b by group] at h
    rw [hw, tmul_smul, smul_smul, h, Units.inv_mul, one_smul]

variable (X Y) in
/-- The action of the R-matrix followed by the swap, as a linear equivalence. -/
def braidingEquiv : X ⊗[k] Y ≃ₗ[k] Y ⊗[k] X :=
  (LinearMap.GeneralLinearGroup.toLinearEquiv
    ⟨act₂ X Y (rMatrix ω), act₂ X Y (rMatrixInvElem ω),
      act₂_rMatrix_inverse.1, act₂_rMatrix_inverse.2⟩).trans (TensorProduct.comm k X Y)

/-- The braiding on homogeneous vectors. -/
theorem braidingEquiv_tmul {a b : G} {v : X} {w : Y} (hv : X.proj a v = v)
    (hw : Y.proj b w = w) :
    braidingEquiv X Y (v ⊗ₜ w) = Y.op (a * b * a⁻¹) a w ⊗ₜ v := by
  change TensorProduct.comm k X Y (act₂ X Y (rMatrix ω) (v ⊗ₜ w)) = _
  rw [act₂_rMatrix hv hw, TensorProduct.comm_tmul]

/-- The braiding commutes with the action. -/
theorem braidingEquiv_op (g x : G) (t : X ⊗[k] Y) :
    braidingEquiv X Y ((X.tensor Y).op g x t) = (Y.tensor X).op g x (braidingEquiv X Y t) :=
  LinearMap.congr_fun ((tensor_ext fun a b v w hv hw => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [op_tensor_tmul hv hw, braidingEquiv_tmul hv hw, op_tensor_tmul (proj_op Y _ _ _) hv]
      by_cases hg : g = x * (a * b) * x⁻¹
      · rw [if_pos hg, if_pos (by rw [hg]; group), map_smul,
          braidingEquiv_tmul (proj_op X _ _ _) (proj_op Y _ _ _), op_op, if_pos rfl, op_op,
          if_pos (by group)]
        have key := gamma_theta_swap (ω := ω) x a b
        rw [show x * (a * b * a⁻¹) * x⁻¹ =
            x * a * x⁻¹ * (x * b * x⁻¹) * (x * a * x⁻¹)⁻¹ by group,
          show x * a * x⁻¹ * x = x * a by group]
        simp only [← smul_tmul', smul_smul, ← Units.val_mul, key]
      · rw [if_neg hg, if_neg (fun e => hg (by rw [e]; group)), map_zero]) :
      (braidingEquiv X Y).toLinearMap ∘ₗ (X.tensor Y).op g x =
        (Y.tensor X).op g x ∘ₗ (braidingEquiv X Y).toLinearMap) t

variable (X Y) in
/-- The braiding of two representations. -/
def braidingIso : X.tensor Y ≅ Y.tensor X :=
  isoMk (X := X.tensor Y) (Y := Y.tensor X) (braidingEquiv X Y)
    braidingEquiv_op

/-- The braiding is natural in the second variable. -/
theorem braidingIso_naturality_right (X : RepObj ω hω) {Y Z : RepObj ω hω} (f : Y ⟶ Z) :
    X ◁ f ≫ (braidingIso X Z).hom = (braidingIso X Y).hom ≫ f ▷ X :=
  Subtype.ext (tensor_ext fun a b v w hv hw => by
  change braidingEquiv X Z (v ⊗ₜ f.1 w) =
    TensorProduct.map f.1 LinearMap.id (braidingEquiv X Y (v ⊗ₜ w))
  rw [braidingEquiv_tmul hv (proj_map f hw), braidingEquiv_tmul hv hw, TensorProduct.map_tmul,
    map_op, LinearMap.id_apply])

/-- The braiding is natural in the first variable. -/
theorem braidingIso_naturality_left {X Y : RepObj ω hω} (f : X ⟶ Y) (Z : RepObj ω hω) :
    f ▷ Z ≫ (braidingIso Y Z).hom = (braidingIso X Z).hom ≫ Z ◁ f :=
  Subtype.ext (tensor_ext fun a b v w hv hw => by
  change braidingEquiv Y Z (f.1 v ⊗ₜ w) =
    TensorProduct.map LinearMap.id f.1 (braidingEquiv X Z (v ⊗ₜ w))
  rw [braidingEquiv_tmul (proj_map f hv) hw, braidingEquiv_tmul hv hw, TensorProduct.map_tmul,
    LinearMap.id_apply])

/-- The first hexagon. -/
theorem braidingIso_hexagon_forward (X Y Z : RepObj ω hω) :
    (α_ X Y Z).hom ≫ (braidingIso X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (braidingIso X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (braidingIso X Z).hom :=
  Subtype.ext (tensor_ext₃ fun a b c u v w hu hv hw => by
  change associatorEquiv Y Z X (braidingEquiv X (Y.tensor Z)
      (associatorEquiv X Y Z ((u ⊗ₜ v) ⊗ₜ w))) =
    TensorProduct.map LinearMap.id (braidingEquiv X Z).toLinearMap
      (associatorEquiv Y X Z (TensorProduct.map (braidingEquiv X Y).toLinearMap LinearMap.id
        ((u ⊗ₜ v) ⊗ₜ w)))
  rw [associatorEquiv_tmul hu hv hw, map_smul, map_smul,
    braidingEquiv_tmul hu (proj_tensor hv hw), op_tensor_tmul hv hw, if_pos rfl,
    ← smul_tmul', map_smul, associatorEquiv_tmul (proj_op _ _ _ _) (proj_op _ _ _ _) hu,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, braidingEquiv_tmul hu hv, LinearMap.id_apply,
    associatorEquiv_tmul (proj_op _ _ _ _) hu hw, map_smul, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, LinearMap.id_apply, braidingEquiv_tmul hu hw]
  simp only [smul_smul, ← Units.val_mul]
  congr 1
  refine congrArg Units.val ?_
  simp only [gamma, show a⁻¹ * (a * b * a⁻¹) * a = b by group,
    show a⁻¹ * (a * c * a⁻¹) * a = c by group]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel)

/-- The second hexagon. -/
theorem braidingIso_hexagon_reverse (X Y Z : RepObj ω hω) :
    (α_ X Y Z).inv ≫ (braidingIso (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (braidingIso Y Z).hom ≫ (α_ X Z Y).inv ≫ (braidingIso X Z).hom ▷ Y :=
  Subtype.ext (tensor_ext₃' fun a b c u v w hu hv hw => by
  change (associatorEquiv Z X Y).symm (braidingEquiv (X.tensor Y) Z
      ((associatorEquiv X Y Z).symm (u ⊗ₜ (v ⊗ₜ w)))) =
    TensorProduct.map (braidingEquiv X Z).toLinearMap LinearMap.id
      ((associatorEquiv X Z Y).symm (TensorProduct.map LinearMap.id
        (braidingEquiv Y Z).toLinearMap (u ⊗ₜ (v ⊗ₜ w))))
  rw [associatorEquiv_symm_tmul hu hv hw, map_smul, map_smul,
    braidingEquiv_tmul (proj_tensor hu hv) hw,
    associatorEquiv_symm_tmul (proj_op _ _ _ _) hu hv, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, braidingEquiv_tmul hv hw, LinearMap.id_apply,
    associatorEquiv_symm_tmul hu (proj_op _ _ _ _) hv, map_smul, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, LinearMap.id_apply, braidingEquiv_tmul hu (proj_op _ _ _ _), op_op,
    if_pos rfl, show a * (b * c * b⁻¹) * a⁻¹ = a * b * c * (a * b)⁻¹ by group]
  simp only [← smul_tmul', smul_smul, ← Units.val_mul]
  congr 1
  refine congrArg Units.val ?_
  simp only [theta, show (a * b)⁻¹ * (a * b * c * (a * b)⁻¹) * (a * b) = c by group,
    show a⁻¹ * (a * b * c * (a * b)⁻¹) * a = b * c * b⁻¹ by group]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel)

instance instBraidedCategory : BraidedCategory (RepObj ω hω) where
  braiding := braidingIso
  braiding_naturality_right := braidingIso_naturality_right
  braiding_naturality_left := braidingIso_naturality_left
  hexagon_forward := braidingIso_hexagon_forward
  hexagon_reverse := braidingIso_hexagon_reverse

variable (ω hω) in
/-- The category `Rep D^ω G` of finite-dimensional representations over a field `k` of the
twisted quantum double of a finite group `G` and a normalized 3-cocycle `ω`, as a `k`-linear
braided monoidal category: the type of objects with the category, additive, linear, monoidal and
braided structures. `TwistedQuantumDouble.Rep` is this category as a type with instances.

An object is a finite-dimensional vector space `V` with a linear map `ρ` from `D^ω G` to the
endomorphisms of `V` that takes products to compositions and the unit to the identity; a morphism
is a linear map that commutes with the action. An element `x` acts on `V ⊗ W` as `Δ x`, the unit
object is `k` with the action `ε`, the associator `(U ⊗ V) ⊗ W ⟶ U ⊗ (V ⊗ W)` is the rebracketing
followed by the action of `φ = ∑ ω(g,h,l)⁻¹ e(g,1) ⊗ e(h,1) ⊗ e(l,1)`, the unitors are those of
vector spaces, and the braiding `V ⊗ W ⟶ W ⊗ V` is the action of `R` followed by the swap.

Convention: `ω` is normalised (the paper's setting); formulas those of `TwistedQuantumDouble` (Rowell–Wang): `e(g,x) e(h,y) = [g = x h x⁻¹] θ_g(x,y) e(g,xy)` and `φ` carries `ω⁻¹`.

See more: mignard-schauenburg-modular-categories-are p.3
See more: rowell-wang-math-tqc p.35 -/
@[reducible]
def bundle : (C : Type (max (u + 1) v)) × (_ : Category.{u} C) × (_ : Preadditive C) ×
    (_ : Linear k C) × (_ : MonoidalCategory C) × BraidedCategory C :=
  ⟨RepObj ω hω, instCategory, instPreadditive, instLinear, instMonoidalCategory,
    instBraidedCategory⟩

end RepObj

/-- The category `Rep D^ω G` as a type: the objects of `RepObj.bundle`, the finite-dimensional
representations of `D^ω G`. The category, additive, linear, monoidal and braided structures of
the bundle are declared after it as instances.

Convention: `ω` is normalised (the paper's setting); formulas are Rowell–Wang's: `e(g,x) e(h,y) = [g = x h x⁻¹] θ_g(x,y) e(g,xy)`, `Δ` with `γ`, `φ` with `ω⁻¹`, braiding the action of `R = ∑ e(g,1) ⊗ e(h,g)` then the swap.

See more: mignard-schauenburg-modular-categories-are p.3
See more: rowell-wang-math-tqc p.35 -/
abbrev Rep : Type (max (u + 1) v) :=
  (RepObj.bundle ω hω).1

namespace Rep

instance instCategory : Category.{u} (Rep ω hω) := (RepObj.bundle ω hω).2.1

instance instPreadditive : Preadditive (Rep ω hω) := (RepObj.bundle ω hω).2.2.1

instance instLinear : Linear k (Rep ω hω) := (RepObj.bundle ω hω).2.2.2.1

instance instMonoidalCategory : MonoidalCategory (Rep ω hω) :=
  (RepObj.bundle ω hω).2.2.2.2.1

instance instBraidedCategory : BraidedCategory (Rep ω hω) :=
  (RepObj.bundle ω hω).2.2.2.2.2

end Rep

end TwistedQuantumDouble
