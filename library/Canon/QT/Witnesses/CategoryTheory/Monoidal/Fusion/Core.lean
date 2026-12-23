import Canon.CategoryTheory.Monoidal.Fusion.Core
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Braided.Transport
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.Tactic.Module

noncomputable section

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.Core

open _root_.CategoryTheory
open MonoidalCategory
open TensorProduct

section SVec

open Limits TensorProduct

namespace Tw

variable {G : Type} [CommGroup G]
variable {M N P Q : FDRep ℂ G}

theorem hom_smul_apply (a : ℂ) (φ : M ⟶ N) (m : M) :
    (a • φ).hom.hom.hom m = a • φ.hom.hom.hom m :=
  rfl

theorem hom_add_apply (φ ψ : M ⟶ N) (m : M) :
    (φ + ψ).hom.hom.hom m = φ.hom.hom.hom m + ψ.hom.hom.hom m :=
  rfl

theorem hom_sub_apply (φ ψ : M ⟶ N) (m : M) :
    (φ - ψ).hom.hom.hom m = φ.hom.hom.hom m - ψ.hom.hom.hom m :=
  rfl

theorem hom_comp_apply (φ : M ⟶ N) (ψ : N ⟶ P) (m : M) :
    (φ ≫ ψ).hom.hom.hom m = ψ.hom.hom.hom (φ.hom.hom.hom m) :=
  rfl

theorem hom_id_apply (m : M) :
    (Action.Hom.hom (𝟙 M)).hom.hom m = m :=
  rfl

theorem whiskerRight_tmul (φ : M ⟶ N) (m : M) (p : P) :
    (φ ▷ P).hom.hom.hom (m ⊗ₜ p) = φ.hom.hom.hom m ⊗ₜ p :=
  rfl

theorem whiskerLeft_tmul (φ : M ⟶ N) (m : M) (p : P) :
    (P ◁ φ).hom.hom.hom (p ⊗ₜ m) = p ⊗ₜ φ.hom.hom.hom m :=
  rfl

theorem braiding_tmul (m : M) (n : N) :
    (β_ M N).hom.hom.hom (m ⊗ₜ n) = n ⊗ₜ m :=
  rfl

theorem associator_hom_tmul (m : M) (n : N) (p : P) :
    (α_ M N P).hom.hom.hom ((m ⊗ₜ n) ⊗ₜ p) = m ⊗ₜ (n ⊗ₜ p) :=
  rfl

theorem associator_inv_tmul (m : M) (n : N) (p : P) :
    (α_ M N P).inv.hom.hom.hom (m ⊗ₜ (n ⊗ₜ p)) = (m ⊗ₜ n) ⊗ₜ p :=
  rfl

theorem hom_ρ_apply (φ : M ⟶ N) (k : G) (m : M) :
    φ.hom.hom.hom (M.ρ k m) = N.ρ k (φ.hom.hom.hom m) := by
  have square := φ.comm k
  exact congr($(square).hom.hom m)

theorem hom_ext' {φ ψ : M ⟶ N}
    (agree : ∀ m, φ.hom.hom.hom m = ψ.hom.hom.hom m) : φ = ψ := by
  ext : 2
  exact LinearMap.ext fun m => agree m

theorem tensor_ext {φ ψ : M ⊗ N ⟶ Q}
    (agree : ∀ (m : M) (n : N), φ.hom.hom.hom (m ⊗ₜ n) = ψ.hom.hom.hom (m ⊗ₜ n)) :
    φ = ψ := by
  ext : 2
  exact TensorProduct.ext' agree

theorem tensor_ext₃ {φ ψ : (M ⊗ N) ⊗ P ⟶ Q}
    (agree : ∀ (m : M) (n : N) (p : P),
      φ.hom.hom.hom ((m ⊗ₜ n) ⊗ₜ p) = ψ.hom.hom.hom ((m ⊗ₜ n) ⊗ₜ p)) :
    φ = ψ := by
  ext : 2
  exact TensorProduct.ext_threefold agree

theorem tensor_ext₃' {φ ψ : M ⊗ (N ⊗ P) ⟶ Q}
    (agree : ∀ (m : M) (n : N) (p : P),
      φ.hom.hom.hom (m ⊗ₜ (n ⊗ₜ p)) = ψ.hom.hom.hom (m ⊗ₜ (n ⊗ₜ p))) :
    φ = ψ := by
  ext : 2
  exact TensorProduct.ext_threefold' agree

/-- The action of a single group element `k` on `M`. Since `G` is commutative, this map commutes
with the whole action, so it is an endomorphism of the representation. -/
def act (k : G) (M : FDRep ℂ G) : M ⟶ M where
  hom := Action.ρ M k
  comm l := by
    change Action.ρ M k * Action.ρ M l = Action.ρ M l * Action.ρ M k
    rw [← map_mul, mul_comm k l, map_mul]

/-- The endomorphism `½ (1 + ρ(s) ⊗ 1 + 1 ⊗ ρ(t) - ρ(s) ⊗ ρ(t))` of `M ⊗ N`. If `m` has a definite
`s`-parity and `n` a definite `t`-parity, it multiplies `m ⊗ n` by the sign
`(-1)^{|m|_s |n|_t}`. -/
def twist (s t : G) (M N : FDRep ℂ G) : M ⊗ N ⟶ M ⊗ N :=
  (2 : ℂ)⁻¹ •
    (𝟙 (M ⊗ N) + act s M ▷ N + M ◁ act t N - act s M ▷ N ≫ M ◁ act t N)

theorem twist_tmul (s t : G) (m : M) (n : N) :
    (twist s t M N).hom.hom.hom (m ⊗ₜ n) =
      (2 : ℂ)⁻¹ • (m ⊗ₜ n + M.ρ s m ⊗ₜ n + m ⊗ₜ N.ρ t n - M.ρ s m ⊗ₜ N.ρ t n) :=
  rfl

/-- The twisted braiding: the sign operator followed by the exchange of factors. -/
def braid (s t : G) (M N : FDRep ℂ G) : M ⊗ N ⟶ N ⊗ M :=
  twist s t M N ≫ (β_ M N).hom

/-- The inverse of `braid`: the exchange of factors followed by the sign operator. -/
def braidInv (s t : G) (M N : FDRep ℂ G) : N ⊗ M ⟶ M ⊗ N :=
  (β_ N M).hom ≫ twist s t M N

theorem braid_tmul (s t : G) (m : M) (n : N) :
    (braid s t M N).hom.hom.hom (m ⊗ₜ n) =
      (2 : ℂ)⁻¹ • (n ⊗ₜ m + n ⊗ₜ M.ρ s m + N.ρ t n ⊗ₜ m - N.ρ t n ⊗ₜ M.ρ s m) := by
  rw [braid, hom_comp_apply, twist_tmul]
  simp only [braiding_tmul, map_sub, map_add, map_smul]

theorem braidInv_tmul (s t : G) (m : M) (n : N) :
    (braidInv s t M N).hom.hom.hom (n ⊗ₜ m) =
      (2 : ℂ)⁻¹ • (m ⊗ₜ n + M.ρ s m ⊗ₜ n + m ⊗ₜ N.ρ t n - M.ρ s m ⊗ₜ N.ρ t n) :=
  rfl

end Tw

/-- A copy of `FDRep ℂ G` meant to carry the braiding `c(m ⊗ n) = (-1)^{|m|_s |n|_t} n ⊗ m`, which
is twisted by two central involutions `s` and `t`. -/
@[nolint unusedArguments]
def Tw (G : Type) [CommGroup G] (_s _t : G) : Type 1 :=
  FDRep ℂ G

namespace Tw

variable {G : Type} [CommGroup G]
variable {s t : G}

instance : LargeCategory (Tw G s t) :=
  inferInstanceAs (LargeCategory (FDRep ℂ G))

instance : Preadditive (Tw G s t) :=
  inferInstanceAs (Preadditive (FDRep ℂ G))

instance : Linear ℂ (Tw G s t) :=
  inferInstanceAs (Linear ℂ (FDRep ℂ G))

instance : MonoidalCategory (Tw G s t) :=
  inferInstanceAs (MonoidalCategory (FDRep ℂ G))

instance : MonoidalPreadditive (Tw G s t) :=
  inferInstanceAs (MonoidalPreadditive (FDRep ℂ G))

instance : MonoidalLinear ℂ (Tw G s t) :=
  inferInstanceAs (MonoidalLinear ℂ (FDRep ℂ G))

variable [hs : Fact (s ^ 2 = 1)] [ht : Fact (t ^ 2 = 1)]

theorem ρ_ρ {k : G} (hk : k ^ 2 = 1) (M : FDRep ℂ G) (m : M) :
    M.ρ k (M.ρ k m) = m := by
  have hkk : k * k = 1 := by rw [← pow_two, hk]
  rw [← Module.End.mul_apply, ← map_mul, hkk, map_one, Module.End.one_apply]

theorem tensor_ρ_tmul {M N : FDRep ℂ G} (k : G) (m : M) (n : N) :
    (M ⊗ N).ρ k (m ⊗ₜ n) = M.ρ k m ⊗ₜ N.ρ k n :=
  rfl

variable (s t) in
theorem braid_braidInv (M N : FDRep ℂ G) :
    braid s t M N ≫ braidInv s t M N = 𝟙 (M ⊗ N) := by
  refine tensor_ext fun m n => ?_
  rw [hom_comp_apply, braid_tmul]
  simp only [braidInv_tmul, map_smul, map_sub, map_add, hom_id_apply, ρ_ρ hs.out, ρ_ρ ht.out]
  match_scalars
  all_goals ring

variable (s t) in
theorem braidInv_braid (M N : FDRep ℂ G) :
    braidInv s t M N ≫ braid s t M N = 𝟙 (N ⊗ M) := by
  refine tensor_ext fun n m => ?_
  rw [hom_comp_apply, braidInv_tmul]
  simp only [braid_tmul, map_smul, map_sub, map_add, hom_id_apply, ρ_ρ hs.out, ρ_ρ ht.out]
  match_scalars
  all_goals ring

omit hs ht in
variable (s t) in
theorem braid_nat_right (M : FDRep ℂ G) {N P : FDRep ℂ G} (φ : N ⟶ P) :
    M ◁ φ ≫ braid s t M P = braid s t M N ≫ φ ▷ M := by
  refine tensor_ext fun m n => ?_
  simp only [hom_comp_apply, braid_tmul, whiskerLeft_tmul, whiskerRight_tmul, hom_ρ_apply,
    map_smul, map_sub, map_add]

omit hs ht in
variable (s t) in
theorem braid_nat_left {M N : FDRep ℂ G} (φ : M ⟶ N) (P : FDRep ℂ G) :
    φ ▷ P ≫ braid s t N P = braid s t M P ≫ P ◁ φ := by
  refine tensor_ext fun m p => ?_
  simp only [hom_comp_apply, braid_tmul, whiskerLeft_tmul, whiskerRight_tmul, hom_ρ_apply,
    map_smul, map_sub, map_add]

omit ht in
variable (s t) in
theorem braid_hex_fwd (M N P : FDRep ℂ G) :
    (α_ M N P).hom ≫ braid s t M (N ⊗ P) ≫ (α_ N P M).hom =
      braid s t M N ▷ P ≫ (α_ N M P).hom ≫ N ◁ braid s t M P := by
  -- how the last whiskered braiding acts on pure tensors
  have inner : ∀ (n : N) (m : M) (p : P), (N ◁ braid s t M P).hom.hom.hom
      (n ⊗ₜ (m ⊗ₜ p)) = n ⊗ₜ (braid s t M P).hom.hom.hom (m ⊗ₜ p) := fun _ _ _ => rfl
  refine tensor_ext₃ fun m n p => ?_
  rw [hom_comp_apply, hom_comp_apply, associator_hom_tmul, braid_tmul]
  rw [hom_comp_apply, hom_comp_apply, whiskerRight_tmul, braid_tmul]
  simp only [inner, braid_tmul, tensor_ρ_tmul, associator_hom_tmul, map_add, map_sub, map_smul,
    add_tmul, sub_tmul, ← smul_tmul', tmul_add, tmul_sub, tmul_smul, ρ_ρ hs.out]
  match_scalars
  all_goals ring

omit hs in
variable (s t) in
theorem braid_hex_rev (M N P : FDRep ℂ G) :
    (α_ M N P).inv ≫ braid s t (M ⊗ N) P ≫ (α_ P M N).inv =
      M ◁ braid s t N P ≫ (α_ M P N).inv ≫ braid s t M P ▷ N := by
  -- how the two whiskered braidings act on pure tensors
  have first : ∀ (m : M) (n : N) (p : P), (M ◁ braid s t N P).hom.hom.hom
      (m ⊗ₜ (n ⊗ₜ p)) = m ⊗ₜ (braid s t N P).hom.hom.hom (n ⊗ₜ p) := fun _ _ _ => rfl
  have last : ∀ (m : M) (p : P) (n : N), (braid s t M P ▷ N).hom.hom.hom
      ((m ⊗ₜ p) ⊗ₜ n) = (braid s t M P).hom.hom.hom (m ⊗ₜ p) ⊗ₜ n := fun _ _ _ => rfl
  refine tensor_ext₃' fun m n p => ?_
  rw [hom_comp_apply, hom_comp_apply, associator_inv_tmul, braid_tmul]
  rw [hom_comp_apply, hom_comp_apply, first, braid_tmul]
  simp only [last, braid_tmul, tensor_ρ_tmul, associator_inv_tmul, map_add, map_sub, map_smul,
    add_tmul, sub_tmul, ← smul_tmul', tmul_add, tmul_sub, tmul_smul, ρ_ρ ht.out]
  match_scalars
  all_goals ring

instance : BraidedCategory (Tw G s t) where
  braiding M N :=
    { hom := braid s t M N
      inv := braidInv s t M N
      hom_inv_id := braid_braidInv s t M N
      inv_hom_id := braidInv_braid s t M N }
  braiding_naturality_right M _ _ φ := braid_nat_right s t M φ
  braiding_naturality_left φ P := braid_nat_left s t φ P
  hexagon_forward M N P := braid_hex_fwd s t M N P
  hexagon_reverse M N P := braid_hex_rev s t M N P

theorem braiding_hom_tmul {u v : G} [Fact (u ^ 2 = 1)] [Fact (v ^ 2 = 1)]
    {M N : FDRep ℂ G} (m : M) (n : N) :
    (β_ (show Tw G u v from M) (show Tw G u v from N)).hom.hom.hom.hom (m ⊗ₜ n) =
      (2 : ℂ)⁻¹ • (n ⊗ₜ m + n ⊗ₜ M.ρ u m + N.ρ v n ⊗ₜ m - N.ρ v n ⊗ₜ M.ρ u m) :=
  braid_tmul u v m n

end Tw

namespace Rep

variable {G : Type} [CommGroup G]

open Tw

/-- The representation on `ℂ` in which `k` acts as the scalar `χ k`. -/
def lineRep (χ : G →* ℂ) : Representation ℂ G ℂ where
  toFun k := χ k • LinearMap.id
  map_one' := by
    rw [map_one, one_smul]
    rfl
  map_mul' k l := by
    refine LinearMap.ext fun z => ?_
    change χ (k * l) * z = χ k * (χ l * z)
    rw [map_mul, mul_assoc]

/-- The one-dimensional object of `FDRep ℂ G` attached to the character `χ`. -/
def line (χ : G →* ℂ) : FDRep ℂ G :=
  FDRep.of (lineRep χ)

/-- The complex number underlying a vector of `line χ`. -/
def toC (χ : G →* ℂ) : line χ →ₗ[ℂ] ℂ :=
  LinearMap.id

/-- The vector of `line χ` given by a complex number. -/
def ofC (χ : G →* ℂ) : ℂ →ₗ[ℂ] line χ :=
  LinearMap.id

@[simp]
theorem toC_ofC (χ : G →* ℂ) (z : ℂ) : toC χ (ofC χ z) = z :=
  rfl

@[simp]
theorem ofC_toC (χ : G →* ℂ) (w : line χ) : ofC χ (toC χ w) = w :=
  rfl

theorem line_ρ (χ : G →* ℂ) (k : G) (w : line χ) :
    toC χ ((line χ).ρ k w) = χ k * toC χ w :=
  rfl

theorem line_ρ' (χ : G →* ℂ) (k : G) (w : line χ) :
    (line χ).ρ k w = χ k • w :=
  rfl

theorem eq_smul_ofC_one (χ : G →* ℂ) (w : line χ) :
    w = toC χ w • ofC χ 1 :=
  calc w = ofC χ (toC χ w) := (ofC_toC χ w).symm
    _ = ofC χ (toC χ w • (1 : ℂ)) := by rw [smul_eq_mul, mul_one]
    _ = toC χ w • ofC χ 1 := map_smul (ofC χ) (toC χ w) (1 : ℂ)

/-- An equivariant linear map, packaged as a morphism of representations. -/
def mkHom {V W : FDRep ℂ G} (L : V →ₗ[ℂ] W)
    (hL : ∀ k v, L (V.ρ k v) = W.ρ k (L v)) : V ⟶ W where
  hom := FGModuleCat.ofHom L
  comm k := by
    ext v
    exact hL k v

theorem mkHom_apply {V W : FDRep ℂ G} (L : V →ₗ[ℂ] W) (hL) (v : V) :
    (mkHom L hL).hom.hom.hom v = L v :=
  rfl

/-- The endomorphisms of a line are the scalars, each being determined by its value at `1`. -/
def lineEndEquiv (χ : G →* ℂ) : (line χ ⟶ line χ) ≃ₗ[ℂ] ℂ where
  toFun φ := toC χ (φ.hom.hom.hom (ofC χ 1))
  map_add' φ ψ := by
    change toC χ (φ.hom.hom.hom (ofC χ 1) + ψ.hom.hom.hom (ofC χ 1)) = _
    exact map_add (toC χ) _ _
  map_smul' z φ := by
    change toC χ (z • φ.hom.hom.hom (ofC χ 1)) = _
    exact map_smul (toC χ) z _
  invFun z := mkHom (z • LinearMap.id) (fun k w => by
    change z • (line χ).ρ k w = (line χ).ρ k (z • w)
    rw [map_smul])
  left_inv φ := hom_ext' fun w => by
    change toC χ (φ.hom.hom.hom (ofC χ 1)) • w = φ.hom.hom.hom w
    calc toC χ (φ.hom.hom.hom (ofC χ 1)) • w
        = toC χ (φ.hom.hom.hom (ofC χ 1)) • toC χ w • ofC χ 1 := by
          rw [← eq_smul_ofC_one χ w]
      _ = toC χ w • toC χ (φ.hom.hom.hom (ofC χ 1)) • ofC χ 1 := smul_comm _ _ _
      _ = toC χ w • φ.hom.hom.hom (ofC χ 1) := by
          rw [← eq_smul_ofC_one χ (φ.hom.hom.hom (ofC χ 1))]
      _ = φ.hom.hom.hom (toC χ w • ofC χ 1) := by rw [map_smul]
      _ = φ.hom.hom.hom w := by rw [← eq_smul_ofC_one χ w]
  right_inv z := by
    change toC χ (z • ofC χ 1) = z
    calc toC χ (z • ofC χ 1) = z • toC χ (ofC χ 1) := map_smul (toC χ) z _
      _ = z * 1 := by rw [toC_ofC, smul_eq_mul]
      _ = z := mul_one z

variable [Fintype G]
variable [DecidableEq G]

instance : NeZero (Nat.card G : ℂ) where
  out := Nat.cast_ne_zero.mpr (by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_ne_zero)

/-- A line is a simple object, because its endomorphism space is one-dimensional. -/
instance line_simple (χ : G →* ℂ) : Simple (line χ) :=
  (FDRep.simple_iff_end_is_rank_one _).2 <|
    (lineEndEquiv χ).finrank_eq.trans <| Module.finrank_self ℂ

/-- When the character `χ` takes only the value `1`, `line χ` is isomorphic to the tensor unit. -/
def lineTrivIso (χ : G →* ℂ) (triv : ∀ k, χ k = 1) : line χ ≅ 𝟙_ (FDRep ℂ G) where
  hom := mkHom (toC χ) (fun k w => by
    change toC χ ((line χ).ρ k w) = toC χ w
    rw [line_ρ, triv k, one_mul])
  inv := mkHom (ofC χ) (fun k w => by
    change ofC χ w = (line χ).ρ k (ofC χ w)
    rw [line_ρ', triv k, one_smul])
  hom_inv_id := by
    refine hom_ext' fun _ => ?_
    exact rfl
  inv_hom_id := by
    refine hom_ext' fun _ => ?_
    exact rfl

/-- The morphism `line χ ⟶ M` that sends `1` to a given eigenvector `e` of character `χ`. -/
def eigIncl {M : FDRep ℂ G} (χ : G →* ℂ) (e : M)
    (he : ∀ k, M.ρ k e = χ k • e) : line χ ⟶ M :=
  mkHom (LinearMap.toSpanSingleton ℂ M e ∘ₗ toC χ) (fun k w => by
    change toC χ ((line χ).ρ k w) • e = M.ρ k (toC χ w • e)
    rw [line_ρ, map_smul, he, smul_smul, mul_comm])

/-- The morphism `M ⟶ line χ` given by a linear functional on `M` that transforms by the
character `χ`. -/
def eigProj {M : FDRep ℂ G} (χ : G →* ℂ) (ev : M →ₗ[ℂ] ℂ)
    (hev : ∀ k m, ev (M.ρ k m) = χ k * ev m) : M ⟶ line χ :=
  mkHom (ofC χ ∘ₗ ev) (fun k m => by
    change ofC χ (ev (M.ρ k m)) = (line χ).ρ k (ofC χ (ev m))
    rw [hev, line_ρ', ← smul_eq_mul, map_smul])

/-- The projection of `M` onto its `χ`-isotypic part, given by the average
`|G|⁻¹ ∑ χ(k⁻¹) ρ(k)`. -/
def proj (χ : G →* ℂ) (M : FDRep ℂ G) : M →ₗ[ℂ] M :=
  (Fintype.card G : ℂ)⁻¹ • ∑ k, χ k⁻¹ • M.ρ k

theorem proj_apply (χ : G →* ℂ) (M : FDRep ℂ G) (m : M) :
    proj χ M m = (Fintype.card G : ℂ)⁻¹ • ∑ k, χ k⁻¹ • M.ρ k m := by
  unfold proj
  simp [LinearMap.sum_apply]

omit [DecidableEq G] [Fintype G] in
theorem ρ_mul_apply (M : FDRep ℂ G) (k l : G) (m : M) :
    M.ρ k (M.ρ l m) = M.ρ (k * l) m := by
  rw [← Module.End.mul_apply, ← map_mul]

theorem ρ_proj (χ : G →* ℂ) (M : FDRep ℂ G) (l : G) (m : M) :
    M.ρ l (proj χ M m) = χ l • proj χ M m := by
  have split : ∀ k : G, χ k⁻¹ = χ l * χ (l * k)⁻¹ := fun k => by
    rw [← map_mul, mul_inv_rev, mul_left_comm, mul_inv_cancel, mul_one]
  -- substitute `l * k` for `k` in the sum
  have shift : ∑ k, χ k⁻¹ • M.ρ (l * k) m = χ l • ∑ k, χ k⁻¹ • M.ρ k m := by
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft l) (fun k => χ k⁻¹ • M.ρ (l * k) m)
      (fun k => χ l • χ k⁻¹ • M.ρ k m) fun k => ?_
    change χ k⁻¹ • M.ρ (l * k) m = χ l • χ (l * k)⁻¹ • M.ρ (l * k) m
    rw [split k, mul_smul]
  rw [proj_apply, map_smul, map_sum]
  simp only [map_smul, ρ_mul_apply]
  rw [shift, smul_comm]

theorem proj_ρ (χ : G →* ℂ) (M : FDRep ℂ G) (l : G) (m : M) :
    proj χ M (M.ρ l m) = χ l • proj χ M m := by
  rw [← ρ_proj χ M l m, proj_apply, proj_apply, map_smul, map_sum]
  simp only [ρ_mul_apply, map_smul, mul_comm]

theorem eig_of_mem (ψ : G →* ℂ) {M : FDRep ℂ G} {m : M}
    (mem : m ∈ LinearMap.range (proj ψ M)) (k : G) :
    M.ρ k m = ψ k • m := by
  obtain ⟨v, rfl⟩ := mem
  exact ρ_proj ψ M k v

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (ψ : ι → G →* ℂ)
variable (orth : ∀ k : G, ∑ i, ψ i k⁻¹ = if k = 1 then (Fintype.card G : ℂ) else 0)

include orth in
theorem sum_proj (M : FDRep ℂ G) (m : M) :
    ∑ i, proj (ψ i) M m = m := by
  have nz : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  -- only the neutral element contributes to the double sum
  have off : ∀ k : G, k ≠ 1 → ∑ i, ψ i k⁻¹ • M.ρ k m = 0 := fun k hk => by
    rw [← Finset.sum_smul, orth k, if_neg hk, zero_smul]
  have total : ∑ i, ∑ k : G, ψ i k⁻¹ • M.ρ k m = (Fintype.card G : ℂ) • m := by
    rw [Finset.sum_comm, Fintype.sum_eq_single 1 off, ← Finset.sum_smul, orth 1, if_pos rfl,
      map_one, Module.End.one_apply]
  calc ∑ i, proj (ψ i) M m
      = ∑ i, (Fintype.card G : ℂ)⁻¹ • ∑ k : G, ψ i k⁻¹ • M.ρ k m :=
        Finset.sum_congr rfl fun i _ => proj_apply (ψ i) M m
    _ = (Fintype.card G : ℂ)⁻¹ • (Fintype.card G : ℂ) • m := by
        rw [← Finset.smul_sum, total]
    _ = m := inv_smul_smul₀ nz m

include orth in
/-- A simple representation is isomorphic to one of the lines `line (ψ i)`. -/
theorem simple_iso (M : FDRep ℂ G) [Simple M] :
    ∃ i, Nonempty (M ≅ line (ψ i)) := by
  have nonzero : ∃ m : M, m ≠ 0 := by
    by_contra! vanish
    exact id_nonzero M (hom_ext' fun m => vanish m)
  obtain ⟨m, hm⟩ := nonzero
  have hit : ∃ i, proj (ψ i) M m ≠ 0 := by
    by_contra! vanish
    refine hm ?_
    calc m = ∑ i, proj (ψ i) M m := (sum_proj ψ orth M m).symm
      _ = 0 := Finset.sum_eq_zero fun i _ => vanish i
  obtain ⟨i, hi⟩ := hit
  let incl : line (ψ i) ⟶ M :=
    eigIncl (ψ i) (proj (ψ i) M m) (fun k => ρ_proj (ψ i) M k m)
  have incl_ne : incl ≠ 0 := by
    intro vanish
    refine hi ?_
    have value := congrArg (fun φ : line (ψ i) ⟶ M => φ.hom.hom.hom (ofC (ψ i) 1)) vanish
    change toC (ψ i) (ofC (ψ i) 1) • proj (ψ i) M m = 0 at value
    rwa [toC_ofC, one_smul] at value
  haveI : IsIso incl := isIso_of_hom_simple incl_ne
  exact ⟨i, ⟨(asIso incl).symm⟩⟩

end Rep

namespace MME

open Tw
open _root_.QT.Witnesses.CategoryTheory.Monoidal.Fusion.Core.Rep

/-- The group of order two, in multiplicative notation. -/
abbrev Z2 : Type :=
  Multiplicative (ZMod 2)

/-- The nontrivial element of `ℤ/2`. -/
def gen : Z2 :=
  Multiplicative.ofAdd 1

theorem gen_mul_gen :
    gen * gen = 1 :=
  rfl

theorem one_ne_gen :
    (1 : Z2) ≠ gen := by
  decide

theorem gen_inv :
    gen⁻¹ = gen :=
  rfl

theorem z2_cases (k : Z2) :
    k = 1 ∨ k = gen := by
  revert k
  decide

theorem sum_z2 {A : Type} [AddCommMonoid A] (u : Z2 → A) :
    ∑ k, u k = u 1 + u gen := by
  have elems : (Finset.univ : Finset Z2) = {1, gen} := by decide
  rw [elems, Finset.sum_pair one_ne_gen]

theorem card_z2 :
    Fintype.card Z2 = 2 :=
  rfl

/-- The two characters of `ℤ/2`, indexed by `ℤ/2` itself: `sg p k` is `-1` when both `p` and `k`
are the generator, and `1` otherwise. -/
def sg (p : Z2) : Z2 →* ℂ where
  toFun k := if p = gen ∧ k = gen then -1 else 1
  map_one' := by simp [one_ne_gen]
  map_mul' k l := by
    obtain rfl | rfl := z2_cases p <;> obtain rfl | rfl := z2_cases k <;>
      obtain rfl | rfl := z2_cases l <;> simp [gen_mul_gen, one_ne_gen, one_ne_gen.symm]

theorem sg_apply (p k : Z2) :
    sg p k = if p = gen ∧ k = gen then -1 else 1 :=
  rfl

theorem sg_h1 (k : Z2) :
    ∑ p, sg p k⁻¹ = if k = 1 then (Fintype.card Z2 : ℂ) else 0 := by
  obtain rfl | rfl := z2_cases k
  all_goals
    simp [one_ne_gen, one_ne_gen.symm, gen_inv, card_z2, sg_apply, sum_z2] <;> norm_num

instance : Fact (gen ^ 2 = 1) where
  out := rfl

/-- Super vector spaces: `Rep(ℤ/2)` equipped with the Koszul sign braiding. -/
abbrev SV : Type 1 :=
  Tw Z2 gen gen

theorem zmod2_cases (n : ZMod 2) :
    n = 0 ∨ n = 1 := by
  revert n
  decide

theorem one_ne_zero_zmod2 :
    (1 : ZMod 2) ≠ 0 := by
  decide

theorem sg_mul (p q k : Z2) :
    sg (p * q) k = sg p k * sg q k := by
  obtain rfl | rfl := z2_cases k <;> obtain rfl | rfl := z2_cases p <;>
    obtain rfl | rfl := z2_cases q <;>
    simp [gen_mul_gen, sg_apply, one_ne_gen, one_ne_gen.symm]

theorem sg_ofAdd_gen (n : ZMod 2) :
    sg (Multiplicative.ofAdd n) gen =
      if n = 0 then 1 else -1 := by
  obtain rfl | rfl := zmod2_cases n
  · simp [sg_apply, one_ne_gen]
  · have both : Multiplicative.ofAdd (1 : ZMod 2) = gen ∧ gen = gen := ⟨rfl, rfl⟩
    rw [sg_apply, if_pos both, if_neg one_ne_zero_zmod2]

/-- Two vectors of the same line commute under the tensor product. -/
theorem tmul_comm_line (ψ : Z2 →* ℂ) (v w : line ψ) :
    w ⊗ₜ[ℂ] v = v ⊗ₜ[ℂ] w := by
  rw [eq_smul_ofC_one ψ v, eq_smul_ofC_one ψ w]
  rw [smul_tmul_smul, smul_tmul_smul, mul_comm (toC ψ w)]

/-- `line ψ` regarded as an object of `sVec`. -/
def svLine (ψ : Z2 →* ℂ) : SV :=
  line ψ

/-- Lines multiply like their characters: if `r = p q` then the tensor product of the lines of `p`
and `q` is the line of `r`, in `sVec`. -/
def lineTensorIso (p q r : Z2 →* ℂ) (mult : ∀ k, r k = p k * q k) :
    svLine p ⊗ svLine q ≅ svLine r where
  hom := mkHom
    (ofC r ∘ₗ TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (toC p) (toC q)))
    (fun k w => by
      refine LinearMap.congr_fun
        (f := (ofC r ∘ₗ TensorProduct.lift
          ((LinearMap.mul ℂ ℂ).compl₁₂ (toC p) (toC q))) ∘ₗ
            (line p ⊗ line q : FDRep ℂ Z2).ρ k)
        (g := (line r).ρ k ∘ₗ ofC r ∘ₗ TensorProduct.lift
          ((LinearMap.mul ℂ ℂ).compl₁₂ (toC p) (toC q)))
        (TensorProduct.ext' fun u v => ?_) w
      change toC p ((line p).ρ k u) * toC q ((line q).ρ k v) =
        toC r ((line r).ρ k (ofC r (toC p u * toC q v)))
      rw [line_ρ p, line_ρ q, line_ρ r, toC_ofC, mult k]
      exact mul_mul_mul_comm _ _ _ _)
  inv := mkHom
    (LinearMap.toSpanSingleton ℂ _ (ofC p 1 ⊗ₜ ofC q 1) ∘ₗ toC r)
    (fun k (z : line r) => by
      change toC r ((line r).ρ k z) • (ofC p 1 ⊗ₜ[ℂ] ofC q 1) =
        (line p ⊗ line q : FDRep ℂ Z2).ρ k (toC r z • (ofC p 1 ⊗ₜ[ℂ] ofC q 1))
      rw [map_smul, line_ρ, mult k]
      change _ = toC r z • ((line p).ρ k (ofC p 1) ⊗ₜ[ℂ] (line q).ρ k (ofC q 1))
      rw [line_ρ' p, line_ρ' q, smul_tmul_smul, smul_smul, mul_comm])
  hom_inv_id := by
    refine tensor_ext (M := line p) (N := line q) fun u v => ?_
    change (toC p u * toC q v) • (ofC p 1 ⊗ₜ[ℂ] ofC q 1) = u ⊗ₜ[ℂ] v
    conv_rhs => rw [eq_smul_ofC_one p u, eq_smul_ofC_one q v, smul_tmul_smul]
  inv_hom_id := hom_ext' fun (z : ℂ) => by
    change ofC r (toC p (toC r z • ofC p 1) * toC q (ofC q 1)) = z
    rw [map_smul, toC_ofC p, toC_ofC q, smul_eq_mul]
    rw [mul_one, mul_one]
    rfl

/-- The sign `(-1)^n` of `n : ℤ/2`, as a unit of `ℂ`. -/
def sgnC (n : ZMod 2) : ℂˣ :=
  if n = 0 then 1 else -1

theorem sgnC_add (m n : ZMod 2) :
    sgnC (m + n) = sgnC m * sgnC n := by
  have double : (1 : ZMod 2) + 1 = 0 := by decide
  obtain rfl | rfl := zmod2_cases m <;> obtain rfl | rfl := zmod2_cases n <;>
    simp [sgnC, double, one_ne_zero_zmod2]

/-- `sgnC` as a homomorphism of additive groups. -/
def sgnHom :
    ZMod 2 →+ Additive ℂˣ :=
  AddMonoidHom.mk' (fun n => Additive.ofMul (sgnC n)) fun m n => by
    rw [sgnC_add]
    rfl

/-- The quadratic form `q(n) = (-1)^{n²}` on `ℤ/2`, with `q(0) = 1` and `q(1) = -1`; it makes
`ℤ/2` a pre-metric group. -/
def ferForm :
    QuadraticMap ℤ (ZMod 2) (Additive ℂˣ) :=
  LinearMap.BilinMap.toQuadraticMap
    ((LinearMap.mul ℤ (ZMod 2)).compr₂ sgnHom.toIntLinearMap)

theorem ferForm_apply (n : ZMod 2) :
    ((Additive.toMul (ferForm n) : ℂˣ) : ℂ) =
      if n = 0 then 1 else -1 := by
  obtain rfl | rfl := zmod2_cases n
  · rfl
  · change ((sgnC ((1 : ZMod 2) * 1) : ℂˣ) : ℂ) = _
    simp [sgnC, one_ne_zero_zmod2]

end MME

end SVec

namespace Deq

open _root_.CategoryTheory.Limits
open _root_.CategoryTheory.BraidedCategory
  _root_.CategoryTheory.BraidedCategory.Deequivariantization

/-- If an isomorphism `f` intertwines two actions of `A`, then so does its inverse `g`. -/
theorem smul_inv_aux {D : Type*} [Category D] [MonoidalCategory D] {A V W : D}
    (actV : A ⊗ V ⟶ V) (actW : A ⊗ W ⟶ W) (f : V ⟶ W) (g : W ⟶ V)
    (lin : actV ≫ f = A ◁ f ≫ actW) (fg : f ≫ g = 𝟙 V) (gf : g ≫ f = 𝟙 W) :
    actW ≫ g = A ◁ g ≫ actV := by
  have undo : A ◁ g ≫ A ◁ f = 𝟙 (A ⊗ W) := by
    rw [← _root_.CategoryTheory.MonoidalCategory.whiskerLeft_comp, gf, whiskerLeft_id]
  calc actW ≫ g = (A ◁ g ≫ A ◁ f) ≫ actW ≫ g := by rw [undo, Category.id_comp]
    _ = A ◁ g ≫ (A ◁ f ≫ actW) ≫ g := by simp only [Category.assoc]
    _ = A ◁ g ≫ (actV ≫ f) ≫ g := by rw [lin]
    _ = A ◁ g ≫ actV := by rw [Category.assoc actV f g, fg, Category.comp_id]

/-- The group of order two, in multiplicative notation. -/
abbrev Z2 : Type :=
  Multiplicative (ZMod 2)

/-- The nontrivial element `u` of `ℤ/2`. -/
def gen : Z2 :=
  Multiplicative.ofAdd 1

theorem gen_mul_gen :
    gen * gen = 1 :=
  rfl

theorem gen_ne_one :
    gen ≠ 1 := by
  decide

theorem z2_cases (k : Z2) :
    k = 1 ∨ k = gen := by
  revert k
  decide

theorem z2_inv (k : Z2) :
    k⁻¹ = k := by
  obtain rfl | rfl := z2_cases k
  · rfl
  · rfl

section Elements

variable {X Y Z W : FDRep ℂ Z2}

theorem hom_comp_apply (φ : X ⟶ Y) (ψ : Y ⟶ Z) (v : X) :
    (φ ≫ ψ).hom.hom.hom v = ψ.hom.hom.hom (φ.hom.hom.hom v) :=
  rfl

theorem whiskerRight_tmul (φ : X ⟶ Y) (v : X) (w : Z) :
    (φ ▷ Z).hom.hom.hom (v ⊗ₜ w) = φ.hom.hom.hom v ⊗ₜ w :=
  rfl

theorem whiskerLeft_tmul (φ : X ⟶ Y) (v : X) (w : Z) :
    (Z ◁ φ).hom.hom.hom (w ⊗ₜ v) = w ⊗ₜ φ.hom.hom.hom v :=
  rfl

theorem braiding_tmul (v : X) (w : Y) :
    (β_ X Y).hom.hom.hom (v ⊗ₜ w) = w ⊗ₜ v :=
  rfl

theorem hom_ρ_apply (φ : X ⟶ Y) (k : Z2) (v : X) :
    φ.hom.hom.hom (X.ρ k v) = Y.ρ k (φ.hom.hom.hom v) := by
  have square := φ.comm k
  exact congr($(square).hom.hom v)

theorem hom_ext' {φ ψ : X ⟶ Y}
    (agree : ∀ v, φ.hom.hom.hom v = ψ.hom.hom.hom v) : φ = ψ := by
  ext : 2
  exact LinearMap.ext fun v => agree v

theorem tensor_ext {φ ψ : X ⊗ Y ⟶ W}
    (agree : ∀ (v : X) (w : Y), φ.hom.hom.hom (v ⊗ₜ w) = ψ.hom.hom.hom (v ⊗ₜ w)) :
    φ = ψ := by
  ext : 2
  exact TensorProduct.ext' fun v w => agree v w

theorem tensor_ext₃ {φ ψ : (X ⊗ Y) ⊗ Z ⟶ W}
    (agree : ∀ (u : X) (v : Y) (w : Z),
      φ.hom.hom.hom ((u ⊗ₜ v) ⊗ₜ w) = ψ.hom.hom.hom ((u ⊗ₜ v) ⊗ₜ w)) :
    φ = ψ := by
  ext : 2
  exact TensorProduct.ext_threefold agree

theorem tensor_ext₃' {φ ψ : X ⊗ (Y ⊗ Z) ⟶ W}
    (agree : ∀ (u : X) (v : Y) (w : Z),
      φ.hom.hom.hom (u ⊗ₜ (v ⊗ₜ w)) = ψ.hom.hom.hom (u ⊗ₜ (v ⊗ₜ w))) :
    φ = ψ := by
  ext : 2
  exact TensorProduct.ext_threefold' agree

end Elements

/-- To give a morphism of `ℤ/2`-representations it is enough to give a linear map that commutes
with the generator `u`. -/
def mkHom {S X : FDRep ℂ Z2} (L : S →ₗ[ℂ] X)
    (hL : ∀ v, L (S.ρ gen v) = X.ρ gen (L v)) : S ⟶ X where
  hom := FGModuleCat.ofHom L
  comm k := by
    obtain rfl | rfl := z2_cases k
    · simp
    · ext v
      exact hL v

theorem mkHom_apply {S X : FDRep ℂ Z2} (L : S →ₗ[ℂ] X) (hL) (v : S) :
    (mkHom L hL).hom.hom.hom v = L v :=
  rfl

/-- The representation of `ℤ/2` on `Fun(ℤ/2, E) = E × E` whose generator exchanges the two
coordinates. -/
def swapRep (E : Type) [AddCommGroup E] [Module ℂ E] :
    Representation ℂ Z2 (E × E) where
  toFun k := if k = 1 then LinearMap.id else (LinearEquiv.prodComm ℂ E E).toLinearMap
  map_one' := if_pos rfl
  map_mul' k l := by
    rcases z2_cases k with rfl | rfl <;> rcases z2_cases l with rfl | rfl
    · simp [Module.End.mul_eq_comp]
    · simp [Module.End.mul_eq_comp, gen_ne_one]
    · simp [Module.End.mul_eq_comp, gen_ne_one]
    · rw [gen_mul_gen, if_pos rfl]
      rw [if_neg gen_ne_one]
      refine LinearMap.ext fun v => ?_
      simp [Module.End.mul_apply]

theorem swapRep_gen (E : Type) [AddCommGroup E] [Module ℂ E] (v : E × E) :
    swapRep E gen v = (v.2, v.1) := by
  rw [swapRep]
  dsimp only [OneHom.coe_mk, MonoidHom.coe_mk]
  rw [if_neg gen_ne_one]
  rfl

theorem swapRep_one (E : Type) [AddCommGroup E] [Module ℂ E] (v : E × E) :
    swapRep E 1 v = v := by
  rw [map_one, Module.End.one_apply]

/-- The object `E × E` of `Rep(ℤ/2)`, that is, the `E`-valued functions on `ℤ/2`. -/
abbrev pairObj (E : FGModuleCat.{0} ℂ) : FDRep ℂ Z2 :=
  FDRep.of (swapRep E)

/-- The object `ℂ × ℂ` of `Rep(ℤ/2)`, that is, the scalar functions on `ℤ/2`. -/
abbrev funA : FDRep ℂ Z2 :=
  FDRep.of (swapRep ℂ)

/-- Multiplication of functions on `ℤ/2`, point by point. -/
def funMul : funA ⊗ funA ⟶ funA :=
  mkHom (LinearMap.mul' ℂ (ℂ × ℂ)) (fun t => by
    refine LinearMap.congr_fun
      (f := LinearMap.mul' ℂ (ℂ × ℂ) ∘ₗ (funA ⊗ funA).ρ gen)
      (g := swapRep ℂ gen ∘ₗ LinearMap.mul' ℂ (ℂ × ℂ))
      (TensorProduct.ext' fun u v => ?_) t
    change swapRep ℂ gen u * swapRep ℂ gen v = swapRep ℂ gen (u * v)
    iterate 3 rw [swapRep_gen]
    rfl)

/-- The constant function `1 = (1, 1)`, as the unit morphism of `Fun(ℤ/2)`. -/
def funOne :
    𝟙_ (FDRep ℂ Z2) ⟶ funA :=
  mkHom (LinearMap.toSpanSingleton ℂ (ℂ × ℂ) 1) (fun z => by
    change z • (1 : ℂ × ℂ) = swapRep ℂ gen (z • 1)
    rw [swapRep_gen]
    rfl)

instance funMonObj :
    MonObj funA where
  one := funOne
  mul := funMul
  one_mul := tensor_ext fun (z : ℂ) (u : ℂ × ℂ) => by
    change (z • (1 : ℂ × ℂ)) * u = z • u
    rw [smul_mul_assoc, _root_.one_mul u]
  mul_one := tensor_ext fun (u : ℂ × ℂ) (z : ℂ) => by
    change u * (z • (1 : ℂ × ℂ)) = z • u
    rw [mul_smul_comm, _root_.mul_one u]
  mul_assoc := tensor_ext₃ fun (u v w : ℂ × ℂ) => by
    change u * v * w = u * (v * w)
    exact _root_.mul_assoc u v w

/-- Since `ℤ/2` is abelian, each `k` acts on a representation by an endomorphism of that
representation. -/
def rhoHom (V : FDRep ℂ Z2) (k : Z2) : V ⟶ V :=
  mkHom (V.ρ k) (fun v => by
    calc V.ρ k (V.ρ gen v) = V.ρ (k * gen) v := by rw [map_mul, Module.End.mul_apply]
      _ = V.ρ (gen * k) v := by rw [_root_.mul_comm k gen]
      _ = V.ρ gen (V.ρ k v) := by rw [map_mul, Module.End.mul_apply])

theorem rhoHom_apply (V : FDRep ℂ Z2) (k : Z2) (v : V) :
    (rhoHom V k).hom.hom.hom v = V.ρ k v :=
  rfl

/-- The endomorphism `rhoHom V k` is invertible, with inverse the action of `k⁻¹`. -/
def rhoIso (V : FDRep ℂ Z2) (k : Z2) : V ≅ V where
  hom := rhoHom V k
  inv := rhoHom V k⁻¹
  hom_inv_id := hom_ext' fun v => by
    change V.ρ k⁻¹ (V.ρ k v) = v
    rw [← Module.End.mul_apply, ← map_mul]
    rw [inv_mul_cancel, map_one, Module.End.one_apply]
  inv_hom_id := hom_ext' fun v => by
    change V.ρ k (V.ρ k⁻¹ v) = v
    rw [← Module.End.mul_apply, ← map_mul]
    rw [mul_inv_cancel, map_one, Module.End.one_apply]

/-- Scalar functions act on `E`-valued functions on `ℤ/2` point by point:
`(u, v) ↦ (u₁ v₁, u₂ v₂)`. -/
def pairSmulLin (E : Type) [AddCommGroup E] [Module ℂ E] :
    (ℂ × ℂ) ⊗[ℂ] (E × E) →ₗ[ℂ] E × E :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun u v => (u.1 • v.1, u.2 • v.2))
    (fun u u' v => by ext <;> simp [add_smul])
    (fun z u v => by ext <;> simp [smul_smul])
    (fun u v v' => by ext <;> simp)
    (fun z u v => by ext <;> simp [smul_comm z]))

@[simp]
theorem pairSmulLin_tmul (E : Type) [AddCommGroup E] [Module ℂ E] (u : ℂ × ℂ) (v : E × E) :
    pairSmulLin E (u ⊗ₜ v) = (u.1 • v.1, u.2 • v.2) :=
  rfl

/-- The action of `Fun(ℤ/2)` on `Fun(ℤ/2, E)`, as a morphism of representations. -/
def pairSmul (E : FGModuleCat.{0} ℂ) :
    funA ⊗ pairObj E ⟶ pairObj E :=
  mkHom (pairSmulLin E) (fun t => by
    refine LinearMap.congr_fun
      (f := pairSmulLin E ∘ₗ (funA ⊗ pairObj E).ρ gen)
      (g := swapRep E gen ∘ₗ pairSmulLin E)
      (TensorProduct.ext' fun u v => ?_) t
    change pairSmulLin E (swapRep ℂ gen u ⊗ₜ swapRep E gen v) = swapRep E gen (pairSmulLin E _)
    rw [pairSmulLin_tmul, pairSmulLin_tmul, swapRep_gen, swapRep_gen, swapRep_gen])

/-- The `Fun(ℤ/2)`-module `e(E) = Fun(ℤ/2, E)` internal to `Rep(ℤ/2)`. -/
abbrev pairMod (E : FGModuleCat.{0} ℂ) :
    Mod (FDRep ℂ Z2) funA where
  X := pairObj E
  mod :=
    { smul := pairSmul E
      one_smul := by
        change MonObj.one ▷ pairObj E ≫ pairSmul E = (λ_ (pairObj E)).hom
        refine tensor_ext fun (z : ℂ) (v : E × E) => ?_
        change pairSmulLin E ((z • (1 : ℂ × ℂ)) ⊗ₜ v) = z • v
        exact Prod.ext (by simp) (by simp)
      mul_smul := by
        change MonObj.mul ▷ pairObj E ≫ pairSmul E =
          (α_ funA funA (pairObj E)).hom ≫ funA ◁ pairSmul E ≫ pairSmul E
        refine tensor_ext₃ fun (a b : ℂ × ℂ) (v : E × E) => ?_
        change pairSmulLin E ((a * b) ⊗ₜ v) = pairSmulLin E (a ⊗ₜ pairSmulLin E (b ⊗ₜ v))
        exact Prod.ext (by simp [smul_smul]) (by simp [smul_smul]) }

/-- On morphisms `e` applies `φ` at both points: `e(φ) = φ × φ`. -/
def pairHom {E F : FGModuleCat.{0} ℂ} (φ : E ⟶ F) :
    pairObj E ⟶ pairObj F :=
  mkHom (φ.hom.hom.prodMap φ.hom.hom) (fun v => by
    change (φ.hom.hom v.2, φ.hom.hom v.1) = swapRep F gen (φ.hom.hom v.1, φ.hom.hom v.2)
    exact (swapRep_gen F (φ.hom.hom v.1, φ.hom.hom v.2)).symm)

theorem pairHom_apply {E F : FGModuleCat.{0} ℂ} (φ : E ⟶ F) (v : E × E) :
    (pairHom φ).hom.hom.hom v = (φ.hom.hom v.1, φ.hom.hom v.2) :=
  rfl

/-- The map `e(φ)` is linear over `Fun(ℤ/2)`. -/
def pairModHom {E F : FGModuleCat.{0} ℂ} (φ : E ⟶ F) :
    pairMod E ⟶ pairMod F :=
  Mod.Hom.mk' (pairHom φ) (by
    change pairSmul E ≫ pairHom φ = funA ◁ pairHom φ ≫ pairSmul F
    refine tensor_ext fun (u : ℂ × ℂ) (v : E × E) => ?_
    change (φ.hom.hom (u.1 • v.1), φ.hom.hom (u.2 • v.2)) =
      (u.1 • φ.hom.hom v.1, u.2 • φ.hom.hom v.2)
    simp)

/-- The functor `e : Vec_fd ⥤ Mod_{Rep(ℤ/2)}(Fun(ℤ/2))` sending `E` to `Fun(ℤ/2, E)`; it is
the model for the de-equivariantization. -/
def pairFunctor :
    FGModuleCat.{0} ℂ ⥤ Mod (FDRep ℂ Z2) funA where
  obj := pairMod
  map := pairModHom
  map_id _ := Mod.hom_ext _ _ <| hom_ext' fun _ => rfl
  map_comp _ _ := Mod.hom_ext _ _ <| hom_ext' fun _ => rfl

/-- Since the braiding of `Rep(ℤ/2)` is symmetric, the identity is a balancing. -/
instance balancedFDRepZ2 :
    BalancedCategory (FDRep ℂ Z2) where
  twist S := Iso.refl S
  twist_naturality φ := by simp
  twist_tensor S T := by simp

instance tensorLeftPreserves (S : FDRep ℂ Z2) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft S) := by
  letI leftDuals := leftRigidCategoryOfRightRigidCategory (C := FDRep ℂ Z2)
  letI closedS := closedOfHasLeftDual S
  exact Adjunction.leftAdjoint_preservesColimits (ihom.adjunction S)

instance tensorRightPreserves (S : FDRep ℂ Z2) :
    PreservesColimitsOfSize.{0, 0} (tensorRight S) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight S)

/-- Evaluation at the first point, `φ ↦ ev₁ ∘ φ`, identifies `Hom(S, Fun(ℤ/2))` with `S*`:
this is Frobenius reciprocity for `Fun(ℤ/2)`. -/
def homFunEquiv (S : FDRep ℂ Z2) :
    (S ⟶ funA) ≃ₗ[ℂ] Module.Dual ℂ S where
  toFun φ := LinearMap.fst ℂ ℂ ℂ ∘ₗ φ.hom.hom.hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun l := mkHom (l.prod (l ∘ₗ S.ρ gen)) (fun v => by
    change (l (S.ρ gen v), l (S.ρ gen (S.ρ gen v))) = swapRep ℂ gen (l v, l (S.ρ gen v))
    rw [swapRep_gen, ← Module.End.mul_apply,
      ← map_mul, gen_mul_gen, map_one, Module.End.one_apply])
  left_inv φ := hom_ext' fun v => by
    have equivariant :
        (φ.hom.hom.hom (S.ρ gen v) : ℂ × ℂ) = swapRep ℂ gen (φ.hom.hom.hom v) :=
      hom_ρ_apply φ gen v
    rw [swapRep_gen] at equivariant
    change ((φ.hom.hom.hom v : ℂ × ℂ).1, (φ.hom.hom.hom (S.ρ gen v) : ℂ × ℂ).1) = φ.hom.hom.hom v
    rw [equivariant]
  right_inv _ := rfl

/-- The linear map `v ↦ v₁ e₁ ⊗ e₁ + v₂ e₂ ⊗ e₂`, whose value at `1` is the separability
idempotent of `Fun(ℤ/2)`. -/
def funDeltaLin :
    (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) :=
  LinearMap.smulRight (LinearMap.fst ℂ ℂ ℂ) (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] ((1, 0) : ℂ × ℂ)) +
    LinearMap.smulRight (LinearMap.snd ℂ ℂ ℂ) (((0, 1) : ℂ × ℂ) ⊗ₜ[ℂ] ((0, 1) : ℂ × ℂ))

theorem funDelta_apply (v : ℂ × ℂ) :
    funDeltaLin v =
      v.1 • (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] ((1, 0) : ℂ × ℂ)) +
        v.2 • (((0, 1) : ℂ × ℂ) ⊗ₜ[ℂ] ((0, 1) : ℂ × ℂ)) :=
  rfl

/-- The comultiplication `Δ` commutes with `ℤ/2`. -/
def funDelta :
    funA ⟶ funA ⊗ funA :=
  mkHom funDeltaLin (fun v => by
    change funDeltaLin (swapRep ℂ gen v) =
      TensorProduct.map (swapRep ℂ gen) (swapRep ℂ gen) (funDeltaLin v)
    simp only [funDelta_apply, swapRep_gen,
      map_add, map_smul, TensorProduct.map_tmul]
    exact add_comm _ _)

theorem mul_e₁ (v : ℂ × ℂ) :
    v * ((1, 0) : ℂ × ℂ) = v.1 • ((1, 0) : ℂ × ℂ) :=
  Prod.ext (by simp) (by simp)

theorem mul_e₂ (v : ℂ × ℂ) :
    v * ((0, 1) : ℂ × ℂ) = v.2 • ((0, 1) : ℂ × ℂ) :=
  Prod.ext (by simp) (by simp)

/-- For the identity functor `ι = 𝟭` of `Rep(ℤ/2)`, the function algebra is `Fun(ℤ/2)`. -/
theorem isFunctionAlgebra_funA :
    IsFunctionAlgebra (𝟭 (FDRep ℂ Z2)) funA where
  full := inferInstance
  faithful := inferInstance
  linear := ⟨inferInstance, by infer_instance⟩
  twist_eq _ := rfl
  mem := (𝟭 _).obj_mem_essImage _
  mul_comm := tensor_ext fun (u v : ℂ × ℂ) => by
    change v * u = u * v
    exact _root_.mul_comm v u
  finrank_simple S _ := by
    change Module.finrank ℂ (S ⟶ funA) = _
    rw [LinearEquiv.finrank_eq (homFunEquiv S), Subspace.dual_finrank_eq]
  separable := by
    refine ⟨funDelta, ?_, ?_, ?_⟩
    · refine hom_ext' fun (u : ℂ × ℂ) => ?_
      change LinearMap.mul' ℂ (ℂ × ℂ) (funDeltaLin u) = u
      rw [funDelta_apply, map_add, map_smul, map_smul]
      rw [LinearMap.mul'_apply, LinearMap.mul'_apply]
      exact Prod.ext (by simp) (by simp)
    · refine (tensor_ext fun (u v : ℂ × ℂ) => ?_).symm
      change LinearMap.rTensor (ℂ × ℂ) (LinearMap.mul' ℂ (ℂ × ℂ))
        ((TensorProduct.assoc ℂ (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ)).symm (u ⊗ₜ funDeltaLin v)) =
          funDeltaLin (u * v)
      simp only [funDelta_apply, tmul_add, tmul_smul,
        map_add, map_smul, TensorProduct.assoc_symm_tmul,
        LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_e₁, mul_e₂,
        ← smul_tmul', smul_smul,
        Prod.fst_mul, Prod.snd_mul, _root_.mul_comm]
    · refine (tensor_ext fun (u v : ℂ × ℂ) => ?_).symm
      change LinearMap.lTensor (ℂ × ℂ) (LinearMap.mul' ℂ (ℂ × ℂ))
        ((TensorProduct.assoc ℂ (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ)) (funDeltaLin u ⊗ₜ v)) =
          funDeltaLin (u * v)
      simp only [funDelta_apply, add_tmul, ← smul_tmul',
        map_add, map_smul, TensorProduct.assoc_tmul,
        LinearMap.lTensor_tmul, LinearMap.mul'_apply, mul_e₁, mul_e₂,
        tmul_smul, ← smul_tmul', smul_smul,
        Prod.fst_mul, Prod.snd_mul, _root_.mul_comm]

/-- `ℤ/2` acts on `Fun(ℤ/2)` by translations; this is the homomorphism `σ` to `Aut(Fun(ℤ/2))`. -/
def funσ : Z2 →* Aut funA where
  toFun k := rhoIso funA k
  map_one' := Iso.ext (hom_ext' fun (v : ℂ × ℂ) => by
    change swapRep ℂ 1 v = v
    exact swapRep_one ℂ v)
  map_mul' k l := Iso.ext (hom_ext' fun v => by
    change funA.ρ (k * l) v = funA.ρ k (funA.ρ l v)
    rw [map_mul funA.ρ k l, Module.End.mul_apply])

theorem funσ_hom_apply (k : Z2) (v : ℂ × ℂ) :
    (funσ k).hom.hom.hom.hom v = swapRep ℂ k v :=
  rfl

/-- The function algebra `Fun(ℤ/2)` together with the translation action `σ`. -/
def funAlg :
    FunctionAlgebra (𝟭 (FDRep ℂ Z2)) funA where
  toIsFunctionAlgebra :=
    isFunctionAlgebra_funA
  σ := funσ
  isMonHom k :=
    { one_hom := hom_ext' fun (z : ℂ) => by
        change swapRep ℂ k (z • 1) = z • (1 : ℂ × ℂ)
        rcases z2_cases k with rfl | rfl
        · exact swapRep_one ℂ _
        · rw [swapRep_gen]
          rfl
      mul_hom := tensor_ext fun (u v : ℂ × ℂ) => by
        change swapRep ℂ k (u * v) = swapRep ℂ k u * swapRep ℂ k v
        rcases z2_cases k with rfl | rfl
        · repeat rw [swapRep_one]
        · rw [swapRep_gen, swapRep_gen, swapRep_gen]
          rfl }
  injective k l same := by
    have agree : ∀ v : ℂ × ℂ, swapRep ℂ k v = swapRep ℂ l v := fun v =>
      congrArg (fun φ : Aut funA => φ.hom.hom.hom.hom v) same
    have atE₁ := agree (1, 0)
    rcases z2_cases k with rfl | rfl <;> rcases z2_cases l with rfl | rfl
    · rfl
    · rw [swapRep_one, swapRep_gen] at atE₁
      simp at atE₁
    · rw [swapRep_one, swapRep_gen] at atE₁
      simp at atE₁
    · rfl

section ModElements

variable (K L : Mod (FDRep ℂ Z2) funA)

/-- The structure morphism `A ⊗ K ⟶ K` of a module over `A = Fun(ℤ/2)`. -/
abbrev γM :
    funA ⊗ K.X ⟶ K.X :=
  ModObj.smul (M := funA) (X := K.X)

/-- The product `u • x` of a function `u ∈ Fun(ℤ/2)` and an element `x` of a module. -/
def msmul (u : ℂ × ℂ) (x : K.X) : K.X :=
  (γM K).hom.hom.hom (u ⊗ₜ x)

theorem msmul_one (x : K.X) :
    msmul K 1 x = x := by
  have unit := congrArg (fun φ => φ.hom.hom.hom ((1 : ℂ) ⊗ₜ x)) (ModObj.one_smul (M := funA) K.X)
  change (γM K).hom.hom.hom (((1 : ℂ) • (1 : ℂ × ℂ)) ⊗ₜ x) = (1 : ℂ) • x at unit
  rw [one_smul, one_smul] at unit
  exact unit

theorem msmul_mul (u v : ℂ × ℂ) (x : K.X) :
    msmul K (u * v) x = msmul K u (msmul K v x) :=
  congrArg (fun φ => φ.hom.hom.hom ((u ⊗ₜ v) ⊗ₜ x)) (ModObj.mul_smul (M := funA) K.X)

theorem msmul_add_left (u v : ℂ × ℂ) (x : K.X) :
    msmul K (u + v) x = msmul K u x + msmul K v x := by
  rw [msmul, add_tmul, map_add]
  rfl

theorem msmul_smul_left (z : ℂ) (u : ℂ × ℂ) (x : K.X) :
    msmul K (z • u) x = z • msmul K u x := by
  rw [msmul, ← smul_tmul', map_smul]
  rfl

theorem msmul_zero_left (x : K.X) :
    msmul K 0 x = 0 := by
  rw [msmul, zero_tmul, map_zero]

theorem msmul_add_right (u : ℂ × ℂ) (x y : K.X) :
    msmul K u (x + y) = msmul K u x + msmul K u y := by
  rw [msmul, tmul_add, map_add]
  rfl

theorem msmul_ρ (u : ℂ × ℂ) (x : K.X) :
    K.X.ρ gen (msmul K u x) = msmul K (swapRep ℂ gen u) (K.X.ρ gen x) :=
  (hom_ρ_apply (γM K) gen (u ⊗ₜ x)).symm

theorem ρ_ρ (S : FDRep ℂ Z2) (v : S) :
    S.ρ gen (S.ρ gen v) = v := by
  have square : S.ρ gen * S.ρ gen = 1 := by rw [← map_mul, gen_mul_gen, map_one]
  exact LinearMap.congr_fun square v

variable {K L} in
theorem modHom_msmul (ψ : K ⟶ L) (u : ℂ × ℂ) (x : K.X) :
    ψ.hom.hom.hom.hom (msmul K u x) = msmul L u (ψ.hom.hom.hom.hom x) :=
  congrArg (fun χ => χ.hom.hom.hom (u ⊗ₜ x)) (IsModHom.smul_hom (A := funA) (f := ψ.hom))

end ModElements

theorem pair_msmul (E : FGModuleCat.{0} ℂ) (u : ℂ × ℂ) (p : E × E) :
    msmul (pairMod E) u p = (u.1 • p.1, u.2 • p.2) :=
  rfl

/-- Faithfulness of `e`: the first component of `e(φ)` recovers `φ`. -/
instance :
    pairFunctor.Faithful where
  map_injective {E F φ ψ} same := by
    ext x
    exact congrArg (fun χ : pairMod E ⟶ pairMod F => (χ.hom.hom.hom.hom (x, 0)).1) same

/-- A module map `e(E) ⟶ e(F)`, regarded as a linear map `E × E → F × F`. -/
abbrev pairModLin {E F : FGModuleCat.{0} ℂ} (ψ : pairMod E ⟶ pairMod F) :
    (E × E) →ₗ[ℂ] (F × F) :=
  ψ.hom.hom.hom.hom

theorem pairMod_hom_inl {E F : FGModuleCat.{0} ℂ} (ψ : pairMod E ⟶ pairMod F) (x : E) :
    pairModLin ψ (x, 0) = ((pairModLin ψ (x, 0)).1, 0) := by
  have project := modHom_msmul ψ ((1, 0) : ℂ × ℂ) (x, 0)
  change pairModLin ψ ((1 : ℂ) • x, (0 : ℂ) • (0 : E)) =
    ((1 : ℂ) • (pairModLin ψ (x, 0)).1, (0 : ℂ) • (pairModLin ψ (x, 0)).2) at project
  simpa using project

theorem pairMod_hom_inr {E F : FGModuleCat.{0} ℂ} (ψ : pairMod E ⟶ pairMod F) (x : E) :
    pairModLin ψ (0, x) = (0, (pairModLin ψ (x, 0)).1) := by
  have exchange := hom_ρ_apply ψ.hom gen (x, 0)
  change pairModLin ψ (0, x) = ((pairModLin ψ (x, 0)).2, (pairModLin ψ (x, 0)).1) at exchange
  rw [exchange, pairMod_hom_inl]

theorem pairMod_hom_eq {E F : FGModuleCat.{0} ℂ} (ψ : pairMod E ⟶ pairMod F) (p : E × E) :
    pairModLin ψ p = ((pairModLin ψ (p.1, 0)).1, (pairModLin ψ (p.2, 0)).1) := by
  have split : p = (p.1, 0) + (0, p.2) := by simp
  conv_lhs => rw [split, map_add, pairMod_hom_inl, pairMod_hom_inr]
  simp

/-- Fullness of `e`: every module map `E × E → F × F` has the form `φ × φ`. -/
instance :
    pairFunctor.Full where
  map_surjective {E F} ψ := by
    refine ⟨ObjectProperty.homMk
      (ModuleCat.ofHom (LinearMap.fst ℂ F F ∘ₗ pairModLin ψ ∘ₗ LinearMap.inl ℂ E E)), ?_⟩
    refine Mod.hom_ext _ _ (hom_ext' fun (v : E × E) => ?_)
    exact (pairMod_hom_eq ψ v).symm

section EssSurj

/-- Multiplication by a fixed `u ∈ Fun(ℤ/2)`, as a linear endomorphism of the module. -/
def smulL (K : Mod (FDRep ℂ Z2) funA) (u : ℂ × ℂ) :
    K.X →ₗ[ℂ] K.X :=
  (γM K).hom.hom.hom ∘ₗ TensorProduct.mk ℂ _ _ u

/-- The image of the idempotent `e₁ = δ_1` on a `Fun(ℤ/2)`-module, i.e. its fibre at the
point `1`. -/
abbrev fibre (K : Mod (FDRep ℂ Z2) funA) :
    FGModuleCat.{0} ℂ :=
  FGModuleCat.of ℂ (LinearMap.range (smulL K (1, 0)))

theorem e1_mul (u : ℂ × ℂ) :
    ((1, 0) : ℂ × ℂ) * u = u.1 • ((1, 0) : ℂ × ℂ) := by
  rw [_root_.mul_comm, mul_e₁]

theorem msmul_fibre (K : Mod (FDRep ℂ Z2) funA) (u : ℂ × ℂ) (x : fibre K) :
    msmul K u x.1 = u.1 • x.1 := by
  obtain ⟨_, ⟨y, rfl⟩⟩ := x
  change msmul K u (msmul K (1, 0) y) = u.1 • msmul K (1, 0) y
  rw [← msmul_mul, mul_e₁, msmul_smul_left]

theorem msmul_e1_ρ_fibre (K : Mod (FDRep ℂ Z2) funA) (x : fibre K) :
    msmul K (1, 0) (K.X.ρ gen x.1) = 0 := by
  rw [← ρ_ρ K.X (msmul K _ _), msmul_ρ, ρ_ρ, swapRep_gen, msmul_fibre]
  simp

/-- The comparison map `Fun(ℤ/2, fibre) → K` given by `(x₁, x₂) ↦ x₁ + u x₂`. -/
def fibreLin (K : Mod (FDRep ℂ Z2) funA) :
    (fibre K × fibre K) →ₗ[ℂ] K.X :=
  (LinearMap.range (smulL K (1, 0))).subtype.coprod
    (K.X.ρ gen ∘ₗ (LinearMap.range (smulL K (1, 0))).subtype)

/-- The map `K → Fun(ℤ/2, fibre)` in the other direction, `x ↦ (e₁ x, e₁ u x)`. -/
def fibreInvLin (K : Mod (FDRep ℂ Z2) funA) :
    K.X →ₗ[ℂ] (fibre K × fibre K) :=
  (smulL K (1, 0)).rangeRestrict.prod ((smulL K (1, 0)).rangeRestrict ∘ₗ K.X.ρ gen)

theorem fibreLin_apply (K : Mod (FDRep ℂ Z2) funA) (p : fibre K × fibre K) :
    fibreLin K p = p.1.1 + K.X.ρ gen p.2.1 :=
  rfl

theorem fibreInvLin_apply_fst (K : Mod (FDRep ℂ Z2) funA) (x : K.X) :
    ((fibreInvLin K x).1 : K.X) = msmul K (1, 0) x :=
  rfl

theorem fibreInvLin_apply_snd (K : Mod (FDRep ℂ Z2) funA) (x : K.X) :
    ((fibreInvLin K x).2 : K.X) = msmul K (1, 0) (K.X.ρ gen x) :=
  rfl

variable
  (M : Mod (FDRep ℂ Z2) funA)

/-- The comparison map as an isomorphism `e(fibre K) ≅ K` between the underlying objects of
`Rep(ℤ/2)`. -/
def fibreIso (K : Mod (FDRep ℂ Z2) funA) :
    pairObj (fibre K) ≅ K.X where
  hom := mkHom (fibreLin K) (fun q => by
    change fibreLin K (q.2, q.1) = K.X.ρ gen (fibreLin K q)
    rw [fibreLin_apply, fibreLin_apply, map_add, ρ_ρ]
    exact add_comm _ _)
  inv := mkHom (fibreInvLin K) (fun y => by
    change fibreInvLin K (K.X.ρ gen y) = swapRep _ gen (fibreInvLin K y)
    rw [swapRep_gen]
    ext
    · rfl
    · exact congrArg (msmul K (1, 0)) (ρ_ρ K.X y))
  hom_inv_id := hom_ext' fun q => by
    change fibreInvLin K (fibreLin K q) = q
    ext
    on_goal 1 => rw [fibreInvLin_apply_fst, fibreLin_apply]
    on_goal 2 => rw [fibreInvLin_apply_snd, fibreLin_apply, map_add, ρ_ρ]
    all_goals
      rw [msmul_add_right, msmul_fibre, msmul_e1_ρ_fibre]
      simp
  inv_hom_id := hom_ext' fun y => by
    have total : ((1, 0) : ℂ × ℂ) + ((0, 1) : ℂ × ℂ) = 1 :=
      Prod.ext (by simp) (by simp)
    change fibreLin K (fibreInvLin K y) = y
    rw [fibreLin_apply, fibreInvLin_apply_fst, fibreInvLin_apply_snd]
    rw [msmul_ρ, ρ_ρ, swapRep_gen, ← msmul_add_left]
    exact (congrArg (fun u : ℂ × ℂ => msmul K u y) total).trans (msmul_one K y)

theorem fibreIso_smul (K : Mod (FDRep ℂ Z2) funA) :
    (pairMod (fibre K)).mod.smul ≫ (fibreIso K).hom =
      funA ◁ (fibreIso K).hom ≫ γM K := by
  apply tensor_ext
  intro (u : ℂ × ℂ) (q : fibre K × fibre K)
  change fibreLin K (u.1 • q.1, u.2 • q.2) = msmul K u (fibreLin K q)
  rw [fibreLin_apply, fibreLin_apply, msmul_add_right, msmul_fibre]
  -- The second summand is a translate: pull the translation out, swapping the coordinates of `u`.
  rw [← ρ_ρ K.X (msmul K u _), msmul_ρ, ρ_ρ]
  rw [msmul_fibre, swapRep_gen]
  simp

/-- The comparison `e(fibre K) ≅ K` is an isomorphism of `Fun(ℤ/2)`-modules. -/
def fibreModIso (K : Mod (FDRep ℂ Z2) funA) :
    pairFunctor.obj (fibre K) ≅ K where
  hom :=
    Mod.Hom.mk' (fibreIso K).hom (fibreIso_smul K)
  inv :=
    Mod.Hom.mk' (fibreIso K).inv (smul_inv_aux _ _ _ _
      (fibreIso_smul K) (fibreIso K).hom_inv_id (fibreIso K).inv_hom_id)
  hom_inv_id := by
    refine Mod.hom_ext _ _ ?_
    exact (fibreIso K).hom_inv_id
  inv_hom_id := by
    refine Mod.hom_ext _ _ ?_
    exact (fibreIso K).inv_hom_id

end EssSurj

instance :
    pairFunctor.EssSurj where
  mem_essImage K := ⟨fibre K, ⟨fibreModIso K⟩⟩

instance :
    pairFunctor.IsEquivalence where

/-- The equivalence `e : Vec_fd ≌ Mod_{Rep(ℤ/2)}(Fun(ℤ/2))`, a model of the
de-equivariantization `Rep(ℤ/2)_{ℤ/2}`. -/
def pairEquivalence :
    FGModuleCat.{0} ℂ ≌ Mod (FDRep ℂ Z2) funA :=
  pairFunctor.asEquivalence

section CoreWitness

/-- Inside `Rep(ℤ/2)`, the whole category `E = Rep(ℤ/2)` is a maximal Tannakian subcategory. -/
theorem isMaximalTannakian_funA : IsMaximalTannakian (𝟭 (FDRep ℂ Z2)) funA := by
  refine ⟨isFunctionAlgebra_funA, ?_⟩
  intros
  exact (𝟭 _).obj_mem_essImage _

/-- Since `Rep(ℤ/2)` is symmetric, the double braiding is trivial and all `Fun(ℤ/2)`-modules
are local. -/
theorem isLocal (K : Mod (FDRep ℂ Z2) funA) :
    K.IsLocal := by
  unfold Mod.IsLocal
  rw [← Category.assoc]
  rw [SymmetricCategory.symmetry, Category.id_comp]

/-- The core `Rep(ℤ/2)⁰_{Fun(ℤ/2)}`: the category of local modules, which is all of them. -/
abbrev CoreZ2 : Type 1 :=
  Core (𝟭 (FDRep ℂ Z2)) funA isMaximalTannakian_funA

instance :
    (ObjectProperty.ι (fun K : Mod (FDRep ℂ Z2) funA => K.IsLocal)).EssSurj where
  mem_essImage K := ⟨⟨K, isLocal K⟩, ⟨Iso.refl _⟩⟩

instance :
    (ObjectProperty.ι (fun K : Mod (FDRep ℂ Z2) funA => K.IsLocal)).IsEquivalence where

/-- The core is `Vec_fd`: compose `e : Vec_fd ≌ Mod_{Rep(ℤ/2)}(Fun(ℤ/2))` with the inverse of
the inclusion of local modules, an equivalence here. -/
def coreEquivalence :
    FGModuleCat.{0} ℂ ≌ CoreZ2 :=
  pairEquivalence.trans
    (ObjectProperty.ι (fun K : Mod (FDRep ℂ Z2) funA => K.IsLocal)).asEquivalence.symm

/-- The action of `k` on `K`, as a module map `ρ_K(k) : K → Res_{σ_k} K`. -/
def translHom (k : Z2) (K : Mod (FDRep ℂ Z2) funA) :
    haveI := funAlg.isMonHom k
    K ⟶ (Mod.comap (funAlg.σ k).hom).obj K :=
  haveI := funAlg.isMonHom k
  Mod.Hom.mk' (rhoHom K.X k) (by
    refine tensor_ext fun (u : ℂ × ℂ) (y : K.X) => ?_
    change K.X.ρ k (msmul K u y) = msmul K (swapRep ℂ k u) (K.X.ρ k y)
    obtain rfl | rfl := z2_cases k
    · rw [map_one, swapRep_one]
      rfl
    · exact msmul_ρ K u y)

/-- The module map `ρ_K(k)` is an isomorphism `K ≅ Res_{σ_k} K`, with inverse `ρ_K(k⁻¹)`. -/
def translIso (k : Z2) (K : Mod (FDRep ℂ Z2) funA) :
    haveI := funAlg.isMonHom k
    K ≅ (Mod.comap (funAlg.σ k).hom).obj K :=
  haveI := funAlg.isMonHom k
  { hom := translHom k K
    inv := Mod.Hom.mk' (rhoHom K.X k⁻¹)
      (smul_inv_aux _ _ _ _
        (IsModHom.smul_hom (A := funA) (f := (translHom k K).hom))
        (rhoIso K.X k).hom_inv_id
        (rhoIso K.X k).inv_hom_id)
    hom_inv_id := Mod.hom_ext _ _ (rhoIso K.X k).hom_inv_id
    inv_hom_id := Mod.hom_ext _ _ (rhoIso K.X k).inv_hom_id }

end CoreWitness

end Deq

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.Core
