import Canon.AlgebraicGeometry.RanSpace.FactorizationAlgebra.Chevalley
import Mathlib.Algebra.Colimit.Module
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Module
import Mathlib.Algebra.Polynomial.Derivative

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.RanSpace.FactorizationAlgebra.Chevalley

variable (k : Type) [CommRing k]

/-- A left `D`-module on `𝔸¹`: a `k`-module with `x`, `∂` and `[∂, x] = 1`. -/
structure DMod1 where
  /-- The underlying `k`-module. -/
  V : ModuleCat.{0} k
  /-- Multiplication by the coordinate `x`. -/
  X : V →ₗ[k] V
  /-- The action of `∂ = d/dx`. -/
  D : V →ₗ[k] V
  ccr : ∀ v, D (X v) - X (D v) = v

/-- A left `D`-module on `𝔸²`: a `k`-module with `x₁, x₂, ∂₁, ∂₂` and the Weyl relations. -/
structure DMod2 where
  /-- The underlying `k`-module. -/
  V : ModuleCat.{0} k
  /-- Multiplication by `x₁`. -/
  X₁ : V →ₗ[k] V
  /-- Multiplication by `x₂`. -/
  X₂ : V →ₗ[k] V
  /-- The action of `∂₁`. -/
  D₁ : V →ₗ[k] V
  /-- The action of `∂₂`. -/
  D₂ : V →ₗ[k] V
  x_comm : ∀ v, X₁ (X₂ v) = X₂ (X₁ v)
  d_comm : ∀ v, D₁ (D₂ v) = D₂ (D₁ v)
  d₁x₂ : ∀ v, D₁ (X₂ v) = X₂ (D₁ v)
  d₂x₁ : ∀ v, D₂ (X₁ v) = X₁ (D₂ v)
  ccr₁ : ∀ v, D₁ (X₁ v) - X₁ (D₁ v) = v
  ccr₂ : ∀ v, D₂ (X₂ v) - X₂ (D₂ v) = v

variable {k}

/-- Morphisms of `D_{𝔸¹}`-modules. -/
@[ext]
structure DMod1.Hom (M N : DMod1 k) where
  /-- The underlying linear map. -/
  f : M.V →ₗ[k] N.V
  hX : ∀ v, f (M.X v) = N.X (f v)
  hD : ∀ v, f (M.D v) = N.D (f v)

/-- Morphisms of `D_{𝔸²}`-modules. -/
@[ext]
structure DMod2.Hom (M N : DMod2 k) where
  /-- The underlying linear map. -/
  f : M.V →ₗ[k] N.V
  hX₁ : ∀ v, f (M.X₁ v) = N.X₁ (f v)
  hX₂ : ∀ v, f (M.X₂ v) = N.X₂ (f v)
  hD₁ : ∀ v, f (M.D₁ v) = N.D₁ (f v)
  hD₂ : ∀ v, f (M.D₂ v) = N.D₂ (f v)

instance : Category (DMod1 k) where
  Hom := DMod1.Hom
  id _ := ⟨LinearMap.id, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.f ∘ₗ f.f, fun v => by simp [f.hX, g.hX], fun v => by simp [f.hD, g.hD]⟩

instance : Category (DMod2 k) where
  Hom := DMod2.Hom
  id _ := ⟨LinearMap.id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨g.f ∘ₗ f.f, fun v => by simp [f.hX₁, g.hX₁], fun v => by simp [f.hX₂, g.hX₂],
    fun v => by simp [f.hD₁, g.hD₁], fun v => by simp [f.hD₂, g.hD₂]⟩

theorem DMod1.hom_ext {M N : DMod1 k} {f g : M ⟶ N} (h : f.f = g.f) : f = g :=
  DMod1.Hom.ext h

theorem DMod2.hom_ext {M N : DMod2 k} {f g : M ⟶ N} (h : f.f = g.f) : f = g :=
  DMod2.Hom.ext h

@[simp] theorem DMod1.id_f (M : DMod1 k) : (𝟙 M : M ⟶ M).f = LinearMap.id := rfl

@[simp] theorem DMod1.comp_f {M N P : DMod1 k} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).f = g.f ∘ₗ f.f := rfl

@[simp] theorem DMod2.id_f (M : DMod2 k) : (𝟙 M : M ⟶ M).f = LinearMap.id := rfl

@[simp] theorem DMod2.comp_f {M N P : DMod2 k} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).f = g.f ∘ₗ f.f := rfl

/-- `M ⊠ N = M ⊗_k N` on `𝔸² = 𝔸¹ × 𝔸¹`. -/
def box (M N : DMod1 k) : DMod2 k where
  V := ModuleCat.of k (M.V ⊗[k] N.V)
  X₁ := TensorProduct.map M.X LinearMap.id
  X₂ := TensorProduct.map LinearMap.id N.X
  D₁ := TensorProduct.map M.D LinearMap.id
  D₂ := TensorProduct.map LinearMap.id N.D
  x_comm v := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  d_comm v := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  d₁x₂ v := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  d₂x₁ v := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  ccr₁ v := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => simp [← TensorProduct.sub_tmul, M.ccr]
    | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [add_sub_add_comm, ha, hb]
  ccr₂ v := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => simp [← TensorProduct.tmul_sub, N.ccr]
    | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [add_sub_add_comm, ha, hb]

/-- Commutation on `M ⊗ N` is checked on pure tensors. -/
theorem tensor_comm_of_tmul {M N M' N' : Type} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] [AddCommGroup M'] [Module k M'] [AddCommGroup N'] [Module k N']
    (F : M ⊗[k] N →ₗ[k] M' ⊗[k] N') (A : M ⊗[k] N →ₗ[k] M ⊗[k] N)
    (B : M' ⊗[k] N' →ₗ[k] M' ⊗[k] N') (h : ∀ m n, F (A (m ⊗ₜ n)) = B (F (m ⊗ₜ n))) :
    ∀ v, F (A v) = B (F v) :=
  fun v => LinearMap.congr_fun (TensorProduct.ext' h : F ∘ₗ A = B ∘ₗ F) v

/-- `(f, g) ↦ f ⊠ g`. -/
def boxMap {M M' N N' : DMod1 k} (f : M ⟶ M') (g : N ⟶ N') : box M N ⟶ box M' N' where
  f := TensorProduct.map f.f g.f
  hX₁ := tensor_comm_of_tmul _ _ _ fun m n => by simp [box, f.hX]
  hX₂ := tensor_comm_of_tmul _ _ _ fun m n => by simp [box, g.hX]
  hD₁ := tensor_comm_of_tmul _ _ _ fun m n => by simp [box, f.hD]
  hD₂ := tensor_comm_of_tmul _ _ _ fun m n => by simp [box, g.hD]

/-- The external tensor product `⊠ : D(𝔸¹) × D(𝔸¹) → D(𝔸²)`. -/
def boxFunctor : DMod1 k × DMod1 k ⥤ DMod2 k where
  obj p := box p.1 p.2
  map fg := boxMap fg.1 fg.2
  map_id _ := DMod2.hom_ext (TensorProduct.map_id)
  map_comp _ _ := DMod2.hom_ext (TensorProduct.map_comp _ _ _ _)

section Loc

variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The transition maps `tʲ⁻ⁱ` of `M →t M →t ⋯`. -/
def locSystem (t : V →ₗ[k] V) : ∀ i j : ℕ, i ≤ j → V →ₗ[k] V := fun i j _ => t ^ (j - i)

/-- `M[t⁻¹] = colim (M →t M →t ⋯)`; copy `n` holds `m / tⁿ`. -/
abbrev Loc (t : V →ₗ[k] V) : Type := Module.DirectLimit (fun _ : ℕ => V) (locSystem t)

/-- `m ↦ m / tⁿ`. -/
noncomputable abbrev locOf (t : V →ₗ[k] V) (n : ℕ) : V →ₗ[k] Loc t :=
  Module.DirectLimit.of k ℕ (fun _ : ℕ => V) (locSystem t) n

theorem locOf_t (t : V →ₗ[k] V) (n : ℕ) (v : V) : locOf t (n + 1) (t v) = locOf t n v := by
  have := Module.DirectLimit.of_f (R := k) (G := fun _ : ℕ => V) (f := locSystem t)
    (i := n) (j := n + 1) (hij := Nat.le_succ n) (x := v)
  simpa [locSystem] using this

theorem locOf_pow (t : V →ₗ[k] V) (n d : ℕ) (v : V) :
    locOf t (n + d) ((t ^ d) v) = locOf t n v := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', Module.End.mul_apply, ← Nat.add_assoc, locOf_t, ih]

/-- `m / tⁿ ↦ A_n m / tⁿ⁺ˢ`, for `A_{n+1} ∘ t = t' ∘ A_n`. -/
noncomputable def locLift (t : V →ₗ[k] V) (t' : W →ₗ[k] W) (s : ℕ) (A : ℕ → V →ₗ[k] W)
    (hA : ∀ n v, A (n + 1) (t v) = t' (A n v)) : Loc t →ₗ[k] Loc t' :=
  Module.DirectLimit.lift k ℕ (fun _ : ℕ => V) (locSystem t) (fun n => locOf t' (n + s) ∘ₗ A n)
    (by
      intro i j hij v
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      simp only [locSystem, Nat.add_sub_cancel_left, LinearMap.comp_apply]
      clear hij
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ', Module.End.mul_apply, ← Nat.add_assoc, hA,
          show i + d + 1 + s = (i + d + s) + 1 by omega, locOf_t, ih])

@[simp] theorem locLift_of (t : V →ₗ[k] V) (t' : W →ₗ[k] W) (s : ℕ) (A : ℕ → V →ₗ[k] W)
    (hA : ∀ n v, A (n + 1) (t v) = t' (A n v)) (n : ℕ) (v : V) :
    locLift t t' s A hA (locOf t n v) = locOf t' (n + s) (A n v) :=
  Module.DirectLimit.lift_of _ _ _

theorem loc_induction (t : V →ₗ[k] V) {C : Loc t → Prop} (h : ∀ n v, C (locOf t n v)) (z : Loc t) :
    C z :=
  Module.DirectLimit.induction_on z h

theorem loc_hom_ext (t : V →ₗ[k] V) {F G : Loc t →ₗ[k] W}
    (h : ∀ n v, F (locOf t n v) = G (locOf t n v)) : F = G :=
  Module.DirectLimit.hom_ext fun n => LinearMap.ext (h n)

theorem locLift_comm (t : V →ₗ[k] V)
    (t' : W →ₗ[k] W) (s : ℕ) (F : V →ₗ[k] W) (hF : ∀ v, F (t v) = t' (F v))
    (A : ℕ → V →ₗ[k] V) (hA : ∀ n v, A (n + 1) (t v) = t (A n v))
    (B : ℕ → W →ₗ[k] W) (hB : ∀ n v, B (n + 1) (t' v) = t' (B n v))
    (h : ∀ n v, F (A n v) = B n (F v)) : ∀ z : Loc t,
    locLift t t' 0 (fun _ => F) (fun _ => hF) (locLift t t s A hA z) =
      locLift t' t' s B hB (locLift t t' 0 (fun _ => F) (fun _ => hF) z) :=
  loc_induction t fun n v => by simp [h]

theorem locLift_id (t : V →ₗ[k] V) :
    locLift t t 0 (fun _ => LinearMap.id) (fun _ _ => rfl) = LinearMap.id :=
  loc_hom_ext t fun n v => by simp

theorem locLift_comp {U : Type} [AddCommGroup U] [Module k U] (t : V →ₗ[k] V)
    (t' : W →ₗ[k] W) (t'' : U →ₗ[k] U) (F : V →ₗ[k] W) (hF : ∀ v, F (t v) = t' (F v))
    (G : W →ₗ[k] U) (hG : ∀ v, G (t' v) = t'' (G v)) :
    locLift t t'' 0 (fun _ => G ∘ₗ F) (fun _ v => by simp [hF, hG]) =
      locLift t' t'' 0 (fun _ => G) (fun _ => hG) ∘ₗ locLift t t' 0 (fun _ => F) (fun _ => hF) :=
  loc_hom_ext t fun n v => by simp

theorem locOf_zero_comm (t : V →ₗ[k] V) (A : ℕ → V →ₗ[k] V)
    (hA : ∀ n v, A (n + 1) (t v) = t (A n v)) (v : V) :
    locOf t 0 (A 0 v) = locLift t t 0 A hA (locOf t 0 v) := by
  simp

theorem locOf_zero_shift (t : V →ₗ[k] V) (A : ℕ → V →ₗ[k] V)
    (hA : ∀ n v, A (n + 1) (t v) = t (A n v)) (B : V →ₗ[k] V) (h : ∀ v, A 0 v = t (B v))
    (v : V) : locOf t 0 (B v) = locLift t t 1 A hA (locOf t 0 v) := by
  rw [locLift_of, h, Nat.zero_add, locOf_t]

theorem locLift_locOf_zero (t : V →ₗ[k] V) (t' : W →ₗ[k] W) (F : V →ₗ[k] W)
    (hF : ∀ v, F (t v) = t' (F v)) (v : V) :
    locOf t' 0 (F v) = locLift t t' 0 (fun _ => F) (fun _ => hF) (locOf t 0 v) := by
  simp

end Loc

namespace DMod2

variable (M : DMod2 k)

/-- `t = x₁ - x₂`, the equation of the diagonal. -/
def tOp : M.V →ₗ[k] M.V := M.X₁ - M.X₂

theorem X₁_t (v : M.V) : M.X₁ (M.tOp v) = M.tOp (M.X₁ v) := by
  simp [tOp, M.x_comm]

theorem X₂_t (v : M.V) : M.X₂ (M.tOp v) = M.tOp (M.X₂ v) := by
  simp [tOp, M.x_comm]

theorem D₁_t (v : M.V) : M.D₁ (M.tOp v) = M.tOp (M.D₁ v) + v := by
  have := M.ccr₁ v
  simp only [tOp, LinearMap.sub_apply, map_sub, M.d₁x₂]
  linear_combination (norm := module) this

theorem D₂_t (v : M.V) : M.D₂ (M.tOp v) = M.tOp (M.D₂ v) - v := by
  have := M.ccr₂ v
  simp only [tOp, LinearMap.sub_apply, map_sub, M.d₂x₁]
  linear_combination (norm := module) -this

/-- `∂₁(m / tⁿ) = (t∂₁m - n m) / tⁿ⁺¹`, the copy-`n` part. -/
def locD₁ (n : ℕ) : M.V →ₗ[k] M.V := M.tOp ∘ₗ M.D₁ - (n : k) • LinearMap.id

/-- `∂₂(m / tⁿ) = (t∂₂m + n m) / tⁿ⁺¹`, the copy-`n` part. -/
def locD₂ (n : ℕ) : M.V →ₗ[k] M.V := M.tOp ∘ₗ M.D₂ + (n : k) • LinearMap.id

theorem locD₁_apply (n : ℕ) (v : M.V) : M.locD₁ n v = M.tOp (M.D₁ v) - (n : k) • v := rfl

theorem locD₂_apply (n : ℕ) (v : M.V) : M.locD₂ n v = M.tOp (M.D₂ v) + (n : k) • v := rfl

theorem locD₁_t (n : ℕ) (v : M.V) : M.locD₁ (n + 1) (M.tOp v) = M.tOp (M.locD₁ n v) := by
  simp only [locD₁_apply, D₁_t, map_add, map_sub, map_smul]
  push_cast
  module

theorem locD₂_t (n : ℕ) (v : M.V) : M.locD₂ (n + 1) (M.tOp v) = M.tOp (M.locD₂ n v) := by
  simp only [locD₂_apply, D₂_t, map_add, map_sub, map_smul]
  push_cast
  module

/-- `j_*j^*M = M[(x₁ - x₂)⁻¹]`, `j : 𝔸² ∖ Δ ↪ 𝔸²`. -/
noncomputable def jj : DMod2 k where
  V := ModuleCat.of k (Loc M.tOp)
  X₁ := locLift M.tOp M.tOp 0 (fun _ => M.X₁) fun _ v => M.X₁_t v
  X₂ := locLift M.tOp M.tOp 0 (fun _ => M.X₂) fun _ v => M.X₂_t v
  D₁ := locLift M.tOp M.tOp 1 M.locD₁ M.locD₁_t
  D₂ := locLift M.tOp M.tOp 1 M.locD₂ M.locD₂_t
  x_comm := loc_induction _ fun n v => by simp [M.x_comm]
  d_comm := loc_induction _ fun n v => by
    simp only [locLift_of]
    congr 1
    simp only [locD₁_apply, locD₂_apply, map_add, map_sub, map_smul, D₁_t, D₂_t, M.d_comm]
    push_cast
    module
  d₁x₂ := loc_induction _ fun n v => by
    simp only [locLift_of, Nat.add_zero]
    congr 1
    simp only [locD₁_apply, map_sub, map_smul, M.d₁x₂, X₂_t]
  d₂x₁ := loc_induction _ fun n v => by
    simp only [locLift_of, Nat.add_zero]
    congr 1
    simp only [locD₂_apply, map_add, map_smul, M.d₂x₁, X₁_t]
  ccr₁ := loc_induction _ fun n v => by
    simp only [locLift_of, Nat.add_zero, ← map_sub]
    rw [← locOf_t M.tOp n v]
    congr 1
    have h := congrArg M.tOp (M.ccr₁ v)
    rw [map_sub] at h
    simp only [locD₁_apply, map_sub, map_smul, X₁_t]
    linear_combination (norm := module) h
  ccr₂ := loc_induction _ fun n v => by
    simp only [locLift_of, Nat.add_zero, ← map_sub]
    rw [← locOf_t M.tOp n v]
    congr 1
    have h := congrArg M.tOp (M.ccr₂ v)
    rw [map_sub] at h
    simp only [locD₂_apply, map_add, map_smul, X₂_t]
    linear_combination (norm := module) h

end DMod2

theorem DMod2.Hom.f_t {M N : DMod2 k} (f : M ⟶ N) (v : M.V) : f.f (M.tOp v) = N.tOp (f.f v) := by
  simp [DMod2.tOp, f.hX₁, f.hX₂]

/-- `j_*j^*` on morphisms. -/
noncomputable def jjMap {M N : DMod2 k} (f : M ⟶ N) : M.jj ⟶ N.jj where
  f := locLift M.tOp N.tOp 0 (fun _ => f.f) fun _ v => f.f_t v
  hX₁ := locLift_comm _ _ 0 _ _ _ (fun _ v => M.X₁_t v) _ (fun _ v => N.X₁_t v) fun _ v => f.hX₁ v
  hX₂ := locLift_comm _ _ 0 _ _ _ (fun _ v => M.X₂_t v) _ (fun _ v => N.X₂_t v) fun _ v => f.hX₂ v
  hD₁ := locLift_comm _ _ 1 _ _ _ M.locD₁_t _ N.locD₁_t fun n v => by
    simp [DMod2.locD₁_apply, f.hD₁, f.f_t]
  hD₂ := locLift_comm _ _ 1 _ _ _ M.locD₂_t _ N.locD₂_t fun n v => by
    simp [DMod2.locD₂_apply, f.hD₂, f.f_t]

/-- The functor `j_*j^*` on `D(𝔸²)`. -/
noncomputable def jjFunctor : DMod2 k ⥤ DMod2 k where
  obj M := M.jj
  map f := jjMap f
  map_id M := DMod2.hom_ext (locLift_id M.tOp)
  map_comp f g := DMod2.hom_ext (locLift_comp _ _ _ _ f.f_t _ g.f_t)

/-- The unit `M → j_*j^*M`, `m ↦ m / 1`. -/
noncomputable def jjUnit : 𝟭 (DMod2 k) ⟶ jjFunctor where
  app M :=
    { f := locOf M.tOp 0
      hX₁ := locOf_zero_comm M.tOp (fun _ => M.X₁) fun _ v => M.X₁_t v
      hX₂ := locOf_zero_comm M.tOp (fun _ => M.X₂) fun _ v => M.X₂_t v
      hD₁ := locOf_zero_shift M.tOp M.locD₁ M.locD₁_t M.D₁ fun v => by
        simp [DMod2.locD₁_apply]
      hD₂ := locOf_zero_shift M.tOp M.locD₂ M.locD₂_t M.D₂ fun v => by
        simp [DMod2.locD₂_apply] }
  naturality M N f := DMod2.hom_ext (LinearMap.ext fun v =>
    locLift_locOf_zero M.tOp N.tOp f.f (fun v => f.f_t v) v)

namespace DMod1

variable (M : DMod1 k)

/-- `u = x₁` on `⨁ₙ M ∂ₜⁿ`: `x` on the coefficients. -/
def dU : (ℕ →₀ M.V) →ₗ[k] ℕ →₀ M.V := Finsupp.mapRange.linearMap M.X

/-- `∂ᵤ = ∂₁ + ∂₂`: `∂` on the coefficients. -/
def dDu : (ℕ →₀ M.V) →ₗ[k] ℕ →₀ M.V := Finsupp.mapRange.linearMap M.D

/-- `∂ₜ = -∂₂`: `m ∂ₜⁿ ↦ m ∂ₜⁿ⁺¹`. -/
def dDt : (ℕ →₀ M.V) →ₗ[k] ℕ →₀ M.V := Finsupp.lmapDomain M.V k Nat.succ

/-- `t = x₁ - x₂`: `m ∂ₜⁿ ↦ -n m ∂ₜⁿ⁻¹` (`t δ = 0`). -/
def dT : (ℕ →₀ M.V) →ₗ[k] ℕ →₀ M.V :=
  Finsupp.lsum k fun n => Finsupp.lsingle (n - 1) ∘ₗ ((-(n : k)) • LinearMap.id)

@[simp] theorem dU_single (n : ℕ) (m : M.V) :
    M.dU (Finsupp.single n m) = Finsupp.single n (M.X m) := by
  simp [dU]

@[simp] theorem dDu_single (n : ℕ) (m : M.V) :
    M.dDu (Finsupp.single n m) = Finsupp.single n (M.D m) := by
  simp [dDu]

@[simp] theorem dDt_single (n : ℕ) (m : M.V) :
    M.dDt (Finsupp.single n m) = Finsupp.single (n + 1) m := by
  simp [dDt]

@[simp] theorem dT_single (n : ℕ) (m : M.V) :
    M.dT (Finsupp.single n m) = Finsupp.single (n - 1) (-(n : k) • m) := by
  simp [dT]

theorem dU_dT : M.dU ∘ₗ M.dT = M.dT ∘ₗ M.dU :=
  Finsupp.lhom_ext fun n m => by simp

theorem dDu_dDt : M.dDu ∘ₗ M.dDt = M.dDt ∘ₗ M.dDu :=
  Finsupp.lhom_ext fun n m => by simp

theorem dDu_dT : M.dDu ∘ₗ M.dT = M.dT ∘ₗ M.dDu :=
  Finsupp.lhom_ext fun n m => by simp

theorem dDt_dU : M.dDt ∘ₗ M.dU = M.dU ∘ₗ M.dDt :=
  Finsupp.lhom_ext fun n m => by simp

theorem dDu_dU : M.dDu ∘ₗ M.dU - M.dU ∘ₗ M.dDu = LinearMap.id :=
  Finsupp.lhom_ext fun n m => by simp [← Finsupp.single_sub, M.ccr]

theorem dDt_dT : M.dDt ∘ₗ M.dT - M.dT ∘ₗ M.dDt = LinearMap.id :=
  Finsupp.lhom_ext fun n m => by
    cases n with
    | zero => simp
    | succ n =>
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, dT_single, dDt_single,
        LinearMap.id_apply, Nat.add_sub_cancel, ← Finsupp.single_sub]
      congr 1
      push_cast
      module

/-- `Δ_!M` for `Δ : 𝔸¹ → 𝔸²`: `x₁ = u`, `x₂ = u - t`, `∂₁ = ∂ᵤ + ∂ₜ`, `∂₂ = -∂ₜ`. -/
def diag : DMod2 k where
  V := ModuleCat.of k (ℕ →₀ M.V)
  X₁ := M.dU
  X₂ := M.dU - M.dT
  D₁ := M.dDu + M.dDt
  D₂ := -M.dDt
  x_comm v := by
    have := LinearMap.congr_fun M.dU_dT v
    simp only [LinearMap.comp_apply] at this
    simp [this]
  d_comm v := by
    have := LinearMap.congr_fun M.dDu_dDt v
    simp only [LinearMap.comp_apply] at this
    simp [this, add_comm]
  d₁x₂ v := by
    have h1 := LinearMap.congr_fun M.dDu_dU v
    have h2 := LinearMap.congr_fun M.dDt_dT v
    have h3 := LinearMap.congr_fun M.dDu_dT v
    have h4 := LinearMap.congr_fun M.dDt_dU v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at h1 h2 h3 h4
    simp only [LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub]
    linear_combination (norm := module) h1 - h2 + h4 - h3
  d₂x₁ v := by
    have := LinearMap.congr_fun M.dDt_dU v
    simp only [LinearMap.comp_apply] at this
    simp [this]
  ccr₁ v := by
    have h1 := LinearMap.congr_fun M.dDu_dU v
    have h4 := LinearMap.congr_fun M.dDt_dU v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at h1 h4
    simp only [LinearMap.add_apply, map_add]
    linear_combination (norm := module) h1 + h4
  ccr₂ v := by
    have h2 := LinearMap.congr_fun M.dDt_dT v
    have h4 := LinearMap.congr_fun M.dDt_dU v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at h2 h4
    simp only [LinearMap.neg_apply, LinearMap.sub_apply, map_sub, map_neg]
    linear_combination (norm := module) h2 - h4

/-- On `Δ_!M`, `t = x₁ - x₂` is `dT`. -/
theorem diag_tOp : M.diag.tOp = M.dT :=
  sub_sub_cancel M.dU M.dT

end DMod1

/-- `Δ_!` on morphisms: `f` on the coefficients. -/
def diagMap {M N : DMod1 k} (f : M ⟶ N) : M.diag ⟶ N.diag where
  f := Finsupp.mapRange.linearMap f.f
  hX₁ v := LinearMap.congr_fun (Finsupp.lhom_ext (φ := Finsupp.mapRange.linearMap f.f ∘ₗ M.dU)
    (ψ := N.dU ∘ₗ Finsupp.mapRange.linearMap f.f) fun n m => by simp [f.hX]) v
  hX₂ v := LinearMap.congr_fun (Finsupp.lhom_ext
    (φ := Finsupp.mapRange.linearMap f.f ∘ₗ (M.dU - M.dT))
    (ψ := (N.dU - N.dT) ∘ₗ Finsupp.mapRange.linearMap f.f) fun n m => by
      simp [f.hX, Finsupp.mapRange_add']) v
  hD₁ v := LinearMap.congr_fun (Finsupp.lhom_ext
    (φ := Finsupp.mapRange.linearMap f.f ∘ₗ (M.dDu + M.dDt))
    (ψ := (N.dDu + N.dDt) ∘ₗ Finsupp.mapRange.linearMap f.f) fun n m => by
      simp [f.hD, Finsupp.mapRange_add']) v
  hD₂ v := LinearMap.congr_fun (Finsupp.lhom_ext
    (φ := Finsupp.mapRange.linearMap f.f ∘ₗ (-M.dDt))
    (ψ := (-N.dDt) ∘ₗ Finsupp.mapRange.linearMap f.f) fun n m => by simp) v

/-- The pushforward `Δ_! : D(𝔸¹) → D(𝔸²)` along the diagonal. -/
def diagFunctor : DMod1 k ⥤ DMod2 k where
  obj M := M.diag
  map f := diagMap f
  map_id _ := DMod2.hom_ext Finsupp.mapRange.linearMap_id
  map_comp f g := DMod2.hom_ext (Finsupp.mapRange.linearMap_comp g.f f.f)

/-- The ambient of the chiral bracket `j_*j^*(A ⊠ A) → Δ_!A` on the curve `X = 𝔸¹` over `ℚ`:
left `D`-modules on `X` and `X²` (Weyl generators), `⊠ = ⊗_ℚ`, `j_*j^*` the localisation at
`x₁ - x₂` with its unit `m ↦ m / 1`, and Kashiwara's `Δ_!M = ⨁ₙ M ∂ₜⁿ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.7.6, unnumbered.
Catalogue: rt-def-commutative-chiral-algebra. -/
noncomputable def dModuleBracketAmbient : ChiralAlgebra.BracketAmbient (DMod1 ℚ) (DMod2 ℚ) where
  boxtimes := Functor.curryObj boxFunctor
  jj := jjFunctor
  unit := jjUnit
  diag := diagFunctor

/-- `𝒪 = ℚ[x]` with `∂ = d/dx`, the structure sheaf of `𝔸¹` as a left `D`-module. -/
def polyDMod : DMod1 ℚ where
  V := ModuleCat.of ℚ (Polynomial ℚ)
  X := LinearMap.mulLeft ℚ Polynomial.X
  D := Polynomial.derivative
  ccr p := by simp [Polynomial.derivative_mul]

/-- The constant function `1 ∈ 𝒪`. -/
def polyOne : polyDMod.V := (1 : Polynomial ℚ)

/-- Non-degeneracy: the unit `Δ_!𝒪 → j_*j^*Δ_!𝒪` kills `δ = 1 · ∂ₜ⁰ ≠ 0` (`t δ = 0`), so
`j_*j^*` is not the identity here. -/
theorem unit_diag_delta :
    Finsupp.single 0 polyOne ≠ 0 ∧
      (dModuleBracketAmbient.unit.app (dModuleBracketAmbient.diag.obj polyDMod)).f
        (Finsupp.single 0 polyOne) = 0 := by
  refine ⟨Finsupp.single_ne_zero.2 (one_ne_zero : (1 : Polynomial ℚ) ≠ 0), ?_⟩
  have hT : polyDMod.dT (Finsupp.single 0 polyOne) = 0 := by simp
  have : polyDMod.diag.tOp (Finsupp.single 0 polyOne) = 0 :=
    (LinearMap.congr_fun (DMod1.diag_tOp polyDMod) _).trans hT
  have h := locOf_t polyDMod.diag.tOp 0 (Finsupp.single 0 polyOne)
  rw [this, map_zero] at h
  exact h.symm

end RT.Witnesses.AlgebraicGeometry.RanSpace.FactorizationAlgebra.Chevalley

end
