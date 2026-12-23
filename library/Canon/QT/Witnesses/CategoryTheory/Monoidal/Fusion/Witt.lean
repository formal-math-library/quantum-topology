import Canon.CategoryTheory.Monoidal.Fusion.Witt
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

noncomputable section

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.Witt

open _root_.CategoryTheory
open MonoidalCategory Limits TensorProduct

namespace Tw

variable {G : Type} [CommGroup G]
variable {X Y Z W : FDRep ℂ G}

theorem hom_smul_apply (r : ℂ) (φ : X ⟶ Y) (p : X) :
    (r • φ).hom.hom.hom p = r • φ.hom.hom.hom p := rfl

theorem hom_add_apply (φ ψ : X ⟶ Y) (p : X) :
    (φ + ψ).hom.hom.hom p = φ.hom.hom.hom p + ψ.hom.hom.hom p := rfl

theorem hom_sub_apply (φ ψ : X ⟶ Y) (p : X) :
    (φ - ψ).hom.hom.hom p = φ.hom.hom.hom p - ψ.hom.hom.hom p := rfl

theorem hom_comp_apply (φ : X ⟶ Y) (ψ : Y ⟶ Z) (p : X) :
    (φ ≫ ψ).hom.hom.hom p = ψ.hom.hom.hom (φ.hom.hom.hom p) := rfl

theorem hom_id_apply (p : X) : (Action.Hom.hom (𝟙 X)).hom.hom p = p := rfl

theorem whiskerRight_tmul (φ : X ⟶ Y) (p : X) (q : Z) :
    (φ ▷ Z).hom.hom.hom (p ⊗ₜ q) = φ.hom.hom.hom p ⊗ₜ q := rfl

theorem whiskerLeft_tmul (φ : X ⟶ Y) (p : X) (q : Z) :
    (Z ◁ φ).hom.hom.hom (q ⊗ₜ p) = q ⊗ₜ φ.hom.hom.hom p := rfl

theorem braiding_tmul (p : X) (q : Y) : (β_ X Y).hom.hom.hom (p ⊗ₜ q) = q ⊗ₜ p := rfl

theorem associator_hom_tmul (p : X) (q : Y) (r : Z) :
    (α_ X Y Z).hom.hom.hom ((p ⊗ₜ q) ⊗ₜ r) = p ⊗ₜ (q ⊗ₜ r) := rfl

theorem associator_inv_tmul (p : X) (q : Y) (r : Z) :
    (α_ X Y Z).inv.hom.hom.hom (p ⊗ₜ (q ⊗ₜ r)) = (p ⊗ₜ q) ⊗ₜ r := rfl

theorem hom_ρ_apply (φ : X ⟶ Y) (k : G) (p : X) :
    φ.hom.hom.hom (X.ρ k p) = Y.ρ k (φ.hom.hom.hom p) := by
  have intertwines := φ.comm k
  exact congr($(intertwines).hom.hom p)

theorem hom_ext' {φ ψ : X ⟶ Y} (agree : ∀ p, φ.hom.hom.hom p = ψ.hom.hom.hom p) : φ = ψ := by
  ext : 2
  refine LinearMap.ext agree

theorem tensor_ext {φ ψ : X ⊗ Y ⟶ W}
    (agree : ∀ (p : X) (q : Y), φ.hom.hom.hom (p ⊗ₜ q) = ψ.hom.hom.hom (p ⊗ₜ q)) :
    φ = ψ := by
  ext : 2
  refine TensorProduct.ext' agree

theorem tensor_ext₃ {φ ψ : (X ⊗ Y) ⊗ Z ⟶ W}
    (agree : ∀ (p : X) (q : Y) (r : Z),
      φ.hom.hom.hom ((p ⊗ₜ q) ⊗ₜ r) = ψ.hom.hom.hom ((p ⊗ₜ q) ⊗ₜ r)) : φ = ψ := by
  ext : 2
  refine TensorProduct.ext_threefold agree

theorem tensor_ext₃' {φ ψ : X ⊗ (Y ⊗ Z) ⟶ W}
    (agree : ∀ (p : X) (q : Y) (r : Z),
      φ.hom.hom.hom (p ⊗ₜ (q ⊗ₜ r)) = ψ.hom.hom.hom (p ⊗ₜ (q ⊗ₜ r))) : φ = ψ := by
  ext : 2
  refine TensorProduct.ext_threefold' agree

/-- As `G` is commutative, the action of any `k : G` on `V` is itself a morphism of
representations. -/
def act (k : G) (V : FDRep ℂ G) : V ⟶ V where
  hom := Action.ρ V k
  comm m := by
    change Action.ρ V k * Action.ρ V m = Action.ρ V m * Action.ρ V k
    have commuting := (Commute.all k m).map (Action.ρ V)
    exact commuting.eq

/-- The endomorphism `½ (1 + ρ(s) ⊗ 1 + 1 ⊗ ρ(t) - ρ(s) ⊗ ρ(t))` of `P ⊗ Q`. On `p ⊗ q`, with
`p` of definite `s`-parity and `q` of definite `t`-parity, it is multiplication by the sign
`(-1)^{|p|_s |q|_t}`. -/
def twist (s t : G) (P Q : FDRep ℂ G) : P ⊗ Q ⟶ P ⊗ Q :=
  (2 : ℂ)⁻¹ • (𝟙 (P ⊗ Q) + act s P ▷ Q + P ◁ act t Q - act s P ▷ Q ≫ P ◁ act t Q)

theorem twist_tmul (s t : G) (p : X) (q : Y) :
    (twist s t X Y).hom.hom.hom (p ⊗ₜ q) =
      (2 : ℂ)⁻¹ • (p ⊗ₜ q + X.ρ s p ⊗ₜ q + p ⊗ₜ Y.ρ t q - X.ρ s p ⊗ₜ Y.ρ t q) := rfl

/-- The twisted braiding: the sign operator followed by the exchange of the factors. -/
def braid (s t : G) (P Q : FDRep ℂ G) : P ⊗ Q ⟶ Q ⊗ P :=
  twist s t P Q ≫ (β_ P Q).hom

/-- The inverse of the twisted braiding: the exchange of the factors followed by the sign
operator. -/
def braidInv (s t : G) (P Q : FDRep ℂ G) : Q ⊗ P ⟶ P ⊗ Q :=
  (β_ Q P).hom ≫ twist s t P Q

theorem braid_tmul (s t : G) (p : X) (q : Y) :
    (braid s t X Y).hom.hom.hom (p ⊗ₜ q) =
      (2 : ℂ)⁻¹ • (q ⊗ₜ p + q ⊗ₜ X.ρ s p + Y.ρ t q ⊗ₜ p - Y.ρ t q ⊗ₜ X.ρ s p) := by
  rw [braid, hom_comp_apply, twist_tmul]
  simp only [braiding_tmul, map_sub, map_add, map_smul]

theorem braidInv_tmul (s t : G) (p : X) (q : Y) :
    (braidInv s t X Y).hom.hom.hom (q ⊗ₜ p) =
      (2 : ℂ)⁻¹ • (p ⊗ₜ q + X.ρ s p ⊗ₜ q + p ⊗ₜ Y.ρ t q - X.ρ s p ⊗ₜ Y.ρ t q) := rfl

end Tw

/-- A copy of `FDRep ℂ G` whose braiding is twisted by two central involutions `s` and `t`,
that is, `c(p ⊗ q) = (-1)^{|p|_s |q|_t} q ⊗ p`. -/
@[nolint unusedArguments]
def Tw (G : Type) [CommGroup G] (_s _t : G) : Type 1 :=
  FDRep ℂ G

namespace Tw

variable {G : Type} [CommGroup G] {s t : G}

instance : LargeCategory (Tw G s t) := inferInstanceAs (LargeCategory (FDRep ℂ G))
instance : Preadditive (Tw G s t) := inferInstanceAs (Preadditive (FDRep ℂ G))
instance : Linear ℂ (Tw G s t) := inferInstanceAs (Linear ℂ (FDRep ℂ G))
instance : MonoidalCategory (Tw G s t) := inferInstanceAs (MonoidalCategory (FDRep ℂ G))
instance : Abelian (Tw G s t) := inferInstanceAs (Abelian (FDRep ℂ G))
instance : MonoidalPreadditive (Tw G s t) := inferInstanceAs (MonoidalPreadditive (FDRep ℂ G))
instance : MonoidalLinear ℂ (Tw G s t) := inferInstanceAs (MonoidalLinear ℂ (FDRep ℂ G))

/-- `FDRep ℂ G` is rigid: its right duals are known, and the symmetric braiding makes them left
duals as well. -/
@[instance_reducible]
def fdrepRigid : RigidCategory (FDRep ℂ G) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

instance : RigidCategory (Tw G s t) := fdrepRigid

theorem ρ_ρ {k : G} (hk : k ^ 2 = 1) (V : FDRep ℂ G) (p : V) : V.ρ k (V.ρ k p) = p :=
  calc V.ρ k (V.ρ k p) = V.ρ (k ^ 2) p := by rw [pow_two, map_mul, Module.End.mul_apply]
    _ = p := by rw [hk, map_one, Module.End.one_apply]

theorem tensor_ρ_tmul {X Y : FDRep ℂ G} (k : G) (p : X) (q : Y) :
    (X ⊗ Y).ρ k (p ⊗ₜ q) = X.ρ k p ⊗ₜ Y.ρ k q := rfl

theorem braid_braidInv (s t : G) [hs : Fact (s ^ 2 = 1)] [ht : Fact (t ^ 2 = 1)]
    (P Q : FDRep ℂ G) : braid s t P Q ≫ braidInv s t P Q = 𝟙 (P ⊗ Q) := by
  refine tensor_ext fun p q => ?_
  rw [hom_comp_apply, braid_tmul]
  simp only [map_smul, map_sub, map_add, braidInv_tmul, hom_id_apply, ρ_ρ hs.out, ρ_ρ ht.out]
  match_scalars
  all_goals ring

theorem braidInv_braid (s t : G) [hs : Fact (s ^ 2 = 1)] [ht : Fact (t ^ 2 = 1)]
    (P Q : FDRep ℂ G) : braidInv s t P Q ≫ braid s t P Q = 𝟙 (Q ⊗ P) := by
  refine tensor_ext fun q p => ?_
  rw [hom_comp_apply, braidInv_tmul]
  simp only [map_smul, map_sub, map_add, braid_tmul, hom_id_apply, ρ_ρ hs.out, ρ_ρ ht.out]
  match_scalars
  all_goals ring

theorem braid_nat_right (s t : G) (P : FDRep ℂ G) {Q R : FDRep ℂ G} (φ : Q ⟶ R) :
    P ◁ φ ≫ braid s t P R = braid s t P Q ≫ φ ▷ P := by
  refine tensor_ext fun p q => ?_
  simp only [hom_comp_apply, whiskerLeft_tmul, whiskerRight_tmul, braid_tmul, hom_ρ_apply,
    map_smul, map_sub, map_add]

theorem braid_nat_left (s t : G) {P Q : FDRep ℂ G} (φ : P ⟶ Q) (R : FDRep ℂ G) :
    φ ▷ R ≫ braid s t Q R = braid s t P R ≫ R ◁ φ := by
  refine tensor_ext fun p r => ?_
  simp only [hom_comp_apply, whiskerLeft_tmul, whiskerRight_tmul, braid_tmul, hom_ρ_apply,
    map_smul, map_sub, map_add]

theorem braid_hex_fwd (s t : G) [hs : Fact (s ^ 2 = 1)] (P Q R : FDRep ℂ G) :
    (α_ P Q R).hom ≫ braid s t P (Q ⊗ R) ≫ (α_ Q R P).hom =
      braid s t P Q ▷ R ≫ (α_ Q P R).hom ≫ Q ◁ braid s t P R := by
  have whisk : ∀ (q : Q) (p : P) (r : R), (Q ◁ braid s t P R).hom.hom.hom
      (q ⊗ₜ (p ⊗ₜ r)) = q ⊗ₜ (braid s t P R).hom.hom.hom (p ⊗ₜ r) := fun _ _ _ => rfl
  refine tensor_ext₃ fun p q r => ?_
  rw [hom_comp_apply, hom_comp_apply, associator_hom_tmul, braid_tmul]
  rw [hom_comp_apply, hom_comp_apply, whiskerRight_tmul, braid_tmul]
  simp only [tensor_ρ_tmul, map_add, map_sub, map_smul, associator_hom_tmul, whisk, add_tmul,
    sub_tmul, ← smul_tmul', braid_tmul, tmul_add, tmul_sub, tmul_smul,
    ρ_ρ hs.out]
  match_scalars
  all_goals ring

theorem braid_hex_rev (s t : G) [ht : Fact (t ^ 2 = 1)] (P Q R : FDRep ℂ G) :
    (α_ P Q R).inv ≫ braid s t (P ⊗ Q) R ≫ (α_ R P Q).inv =
      P ◁ braid s t Q R ≫ (α_ P R Q).inv ≫ braid s t P R ▷ Q := by
  have whiskL : ∀ (p : P) (q : Q) (r : R), (P ◁ braid s t Q R).hom.hom.hom
      (p ⊗ₜ (q ⊗ₜ r)) = p ⊗ₜ (braid s t Q R).hom.hom.hom (q ⊗ₜ r) := fun _ _ _ => rfl
  have whiskR : ∀ (p : P) (r : R) (q : Q), (braid s t P R ▷ Q).hom.hom.hom
      ((p ⊗ₜ r) ⊗ₜ q) = (braid s t P R).hom.hom.hom (p ⊗ₜ r) ⊗ₜ q := fun _ _ _ => rfl
  refine tensor_ext₃' fun p q r => ?_
  rw [hom_comp_apply, hom_comp_apply, associator_inv_tmul, braid_tmul]
  rw [hom_comp_apply, hom_comp_apply, whiskL, braid_tmul]
  simp only [tensor_ρ_tmul, map_add, map_sub, map_smul, associator_inv_tmul, whiskR, add_tmul,
    sub_tmul, ← smul_tmul', braid_tmul, tmul_add, tmul_sub, tmul_smul,
    ρ_ρ ht.out]
  match_scalars
  all_goals ring

variable [Fact (s ^ 2 = 1)] [Fact (t ^ 2 = 1)]

instance : BraidedCategory (Tw G s t) where
  braiding P Q :=
    { hom := braid s t P Q
      inv := braidInv s t P Q
      hom_inv_id := braid_braidInv s t P Q
      inv_hom_id := braidInv_braid s t P Q }
  braiding_naturality_right P _ _ φ := braid_nat_right s t P φ
  braiding_naturality_left φ R := braid_nat_left s t φ R
  hexagon_forward P Q R := braid_hex_fwd s t P Q R
  hexagon_reverse P Q R := braid_hex_rev s t P Q R

theorem braiding_hom_tmul {u v : G} [Fact (u ^ 2 = 1)] [Fact (v ^ 2 = 1)]
    {X Y : FDRep ℂ G} (p : X) (q : Y) :
    (β_ (show Tw G u v from X)
        (show Tw G u v from Y)).hom.hom.hom.hom (p ⊗ₜ q) =
      (2 : ℂ)⁻¹ • (q ⊗ₜ p + q ⊗ₜ X.ρ u p + Y.ρ v q ⊗ₜ p - Y.ρ v q ⊗ₜ X.ρ u p) :=
  braid_tmul u v p q

end Tw

namespace Rep

attribute [local instance]
  Abelian.hasFiniteBiproducts

variable {G : Type} [CommGroup G]

open Tw

/-- The representation on `ℂ` where each `k` acts as the scalar `χ k`. -/
def lineRep (χ : G →* ℂ) : Representation ℂ G ℂ where
  toFun k := χ k • LinearMap.id
  map_one' := by
    rw [map_one, one_smul]
    rfl
  map_mul' k m := by
    ext
    simp [mul_comm, Module.End.mul_apply]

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
theorem toC_ofC (χ : G →* ℂ) (w : ℂ) : toC χ (ofC χ w) = w := rfl

@[simp]
theorem ofC_toC (χ : G →* ℂ) (p : line χ) : ofC χ (toC χ p) = p := rfl

theorem line_ρ (χ : G →* ℂ) (k : G) (p : line χ) :
    toC χ ((line χ).ρ k p) = χ k * toC χ p := rfl

theorem line_ρ' (χ : G →* ℂ) (k : G) (p : line χ) : (line χ).ρ k p = χ k • p := rfl

theorem eq_smul_ofC_one (χ : G →* ℂ) (p : line χ) : p = toC χ p • ofC χ 1 :=
  calc p = ofC χ (toC χ p * 1) := by rw [mul_one, ofC_toC]
    _ = toC χ p • ofC χ 1 := by rw [← smul_eq_mul, map_smul]

/-- An equivariant linear map, regarded as a morphism of representations. -/
def mkHom {S X : FDRep ℂ G} (T : S →ₗ[ℂ] X) (hT : ∀ k p, T (S.ρ k p) = X.ρ k (T p)) :
    S ⟶ X where
  hom := FGModuleCat.ofHom T
  comm k := by
    ext p
    exact hT k p

theorem mkHom_apply {S X : FDRep ℂ G} (T : S →ₗ[ℂ] X) (hT) (p : S) :
    (mkHom T hT).hom.hom.hom p = T p := rfl

/-- Evaluation at `1` identifies the endomorphisms of a line with the scalars. -/
def lineEndEquiv (χ : G →* ℂ) : (line χ ⟶ line χ) ≃ₗ[ℂ] ℂ where
  toFun φ := toC χ (φ.hom.hom.hom (ofC χ 1))
  map_add' φ ψ := by
    change toC χ (φ.hom.hom.hom _ + ψ.hom.hom.hom _) = _
    rw [map_add]
  map_smul' r φ := by
    change toC χ (r • φ.hom.hom.hom _) = _
    rw [map_smul]
    rfl
  invFun r := mkHom (r • LinearMap.id) (fun k p => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply]
    rw [LinearMap.id_apply, LinearMap.id_apply, map_smul])
  left_inv φ := hom_ext' fun p => by
    change toC χ (φ.hom.hom.hom (ofC χ 1)) • p = φ.hom.hom.hom p
    conv_rhs => rw [eq_smul_ofC_one χ p, map_smul]
    conv_lhs => rw [eq_smul_ofC_one χ p, smul_smul]
    conv_rhs => rw [eq_smul_ofC_one χ (φ.hom.hom.hom (ofC χ 1)), smul_smul]
    rw [mul_comm]
  right_inv r := by
    change toC χ (r • ofC χ 1) = r
    calc toC χ (r • ofC χ 1) = r * 1 := by rw [map_smul, toC_ofC, smul_eq_mul]
      _ = r := mul_one r

theorem ρ_mul_apply (V : FDRep ℂ G) (k m : G) (p : V) :
    V.ρ k (V.ρ m p) = V.ρ (k * m) p := by
  rw [map_mul, Module.End.mul_apply]

variable [Fintype G]
variable [DecidableEq G]

instance : NeZero (Nat.card G : ℂ) where
  out := by
    rw [Nat.card_eq_fintype_card, Nat.cast_ne_zero]
    exact Fintype.card_ne_zero

/-- A line has a one-dimensional endomorphism space, so it is a simple object. -/
instance line_simple (χ : G →* ℂ) : Simple (line χ) := by
  have end_dim := (lineEndEquiv χ).finrank_eq.trans (Module.finrank_self ℂ)
  exact (FDRep.simple_iff_end_is_rank_one _).2 end_dim

/-- The line of a character that is constantly `1` is isomorphic to the monoidal unit. -/
def lineTrivIso (χ : G →* ℂ) (hχ : ∀ k, χ k = 1) : line χ ≅ 𝟙_ (FDRep ℂ G) where
  hom := mkHom (toC χ) (fun k p => by
    change toC χ ((line χ).ρ k p) = toC χ p
    rw [line_ρ, hχ, one_mul])
  inv := mkHom (ofC χ) (fun k p => by
    change ofC χ p = (line χ).ρ k (ofC χ p)
    rw [line_ρ', hχ, one_smul])
  hom_inv_id := by
    refine hom_ext' fun p => ?_
    exact rfl
  inv_hom_id := by
    refine hom_ext' fun p => ?_
    exact rfl

/-- The morphism `line χ ⟶ X` that takes `1` to a given eigenvector `w` of character `χ`. -/
def eigIncl {X : FDRep ℂ G} (χ : G →* ℂ) (w : X) (hw : ∀ k, X.ρ k w = χ k • w) :
    line χ ⟶ X :=
  mkHom (LinearMap.toSpanSingleton ℂ X w ∘ₗ toC χ) (fun k p => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, line_ρ]
    rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply]
    rw [map_smul, hw, smul_smul, mul_comm])

/-- The morphism `X ⟶ line χ` given by a linear functional that transforms by the
character `χ`. -/
def eigProj {X : FDRep ℂ G} (χ : G →* ℂ) (f : X →ₗ[ℂ] ℂ)
    (hf : ∀ k p, f (X.ρ k p) = χ k * f p) : X ⟶ line χ :=
  mkHom (ofC χ ∘ₗ f) (fun k p => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hf]
    rw [line_ρ', ← smul_eq_mul, map_smul])

/-- The average `|G|⁻¹ ∑ χ(k⁻¹) ρ(k)`, a projection of `V` onto its `χ`-isotypic part. -/
def proj (χ : G →* ℂ) (V : FDRep ℂ G) : V →ₗ[ℂ] V :=
  (Fintype.card G : ℂ)⁻¹ • ∑ k, χ k⁻¹ • V.ρ k

theorem proj_apply (χ : G →* ℂ) (V : FDRep ℂ G) (p : V) :
    proj χ V p = (Fintype.card G : ℂ)⁻¹ • ∑ k, χ k⁻¹ • V.ρ k p := by
  simp [LinearMap.sum_apply, proj]

theorem ρ_proj (χ : G →* ℂ) (V : FDRep ℂ G) (k : G) (p : V) :
    V.ρ k (proj χ V p) = χ k • proj χ V p := by
  have absorb : ∀ m : G,
      χ m⁻¹ • V.ρ (k * m) p = χ k • χ (k * m)⁻¹ • V.ρ (k * m) p := fun m => by
    rw [smul_smul, ← map_mul χ, mul_inv, mul_inv_cancel_left]
  have translate : ∑ m, χ m⁻¹ • V.ρ (k * m) p = χ k • ∑ m, χ m⁻¹ • V.ρ m p := by
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun m => ?_
    simpa only [Equiv.coe_mulLeft] using absorb m
  calc V.ρ k (proj χ V p)
      = (Fintype.card G : ℂ)⁻¹ • ∑ m, χ m⁻¹ • V.ρ (k * m) p := by
        rw [proj_apply, map_smul, map_sum]
        simp only [map_smul, ρ_mul_apply]
    _ = (Fintype.card G : ℂ)⁻¹ • χ k • ∑ m, χ m⁻¹ • V.ρ m p := by rw [translate]
    _ = χ k • proj χ V p := by rw [proj_apply, smul_comm]

theorem proj_ρ (χ : G →* ℂ) (V : FDRep ℂ G) (k : G) (p : V) :
    proj χ V (V.ρ k p) = χ k • proj χ V p := by
  have commutes : ∀ m : G, V.ρ m (V.ρ k p) = V.ρ k (V.ρ m p) := fun m => by
    rw [ρ_mul_apply, mul_comm, ρ_mul_apply]
  calc proj χ V (V.ρ k p) = V.ρ k (proj χ V p) := by
        rw [proj_apply χ V p, map_smul, map_sum, proj_apply]
        simp only [map_smul, commutes]
    _ = χ k • proj χ V p := ρ_proj χ V k p

theorem eig_of_mem (χ : G →* ℂ) {V : FDRep ℂ G} {p : V}
    (hp : p ∈ LinearMap.range (proj χ V)) (k : G) : V.ρ k p = χ k • p := by
  obtain ⟨q, rfl⟩ := hp
  exact ρ_proj χ V k q

variable {I : Type} [Fintype I] [DecidableEq I]
variable (ψ : I → G →* ℂ)
variable
  (complete : ∀ k : G, ∑ i, ψ i k⁻¹ = if k = 1 then (Fintype.card G : ℂ) else 0)
  (orth : ∀ i i', ∑ k, ψ i k⁻¹ * ψ i' k = if i = i' then (Fintype.card G : ℂ) else 0)

include orth in
theorem proj_eig (i i' : I) {V : FDRep ℂ G} (p : V) (hp : ∀ k, V.ρ k p = ψ i' k • p) :
    proj (ψ i) V p = if i = i' then p else 0 := by
  have order_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc proj (ψ i) V p
      = (Fintype.card G : ℂ)⁻¹ • (∑ k, ψ i k⁻¹ * ψ i' k) • p := by
        rw [proj_apply, Finset.sum_smul]
        simp only [hp, smul_smul]
    _ = if i = i' then p else 0 := by
        rw [orth i i']
        split_ifs
        · rw [smul_smul, inv_mul_cancel₀ order_ne, one_smul]
        · rw [zero_smul, smul_zero]

include complete in
theorem sum_proj (V : FDRep ℂ G) (p : V) :
    ∑ i, proj (ψ i) V p = p := by
  have order_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have swapped : ∑ i, ∑ k, ψ i k⁻¹ • V.ρ k p = (Fintype.card G : ℂ) • p :=
    calc ∑ i, ∑ k, ψ i k⁻¹ • V.ρ k p = ∑ k, (∑ i, ψ i k⁻¹) • V.ρ k p := by
          simp only [Finset.sum_smul]
          exact Finset.sum_comm
      _ = (Fintype.card G : ℂ) • p := by
          simp only [complete, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
            if_true, map_one, Module.End.one_apply]
  simp only [proj_apply, ← Finset.smul_sum]
  rw [swapped, smul_smul, inv_mul_cancel₀ order_ne, one_smul]

section Decomp

variable (V : FDRep ℂ G)

/-- The index set for the lines in `V`: a character, and the position of a basis vector in its
isotypic part. -/
abbrev Idx :=
  Σ i : I, Fin (Module.finrank ℂ (LinearMap.range (proj (ψ i) V)))

/-- A basis, chosen once and for all, of the `ψ i`-isotypic part of `V`. -/
def bas (i : I) :=
  Module.finBasis ℂ (LinearMap.range (proj (ψ i) V))

/-- The one-dimensional representation that belongs to an index. -/
def summand (a : Idx ψ V) : FDRep ℂ G :=
  line (ψ a.1)

/-- The inclusion of an indexed line in `V`, with `1` going to the basis vector. -/
def ιS (a : Idx ψ V) : summand ψ V a ⟶ V :=
  eigIncl (ψ a.1) (bas ψ V a.1 a.2) (eig_of_mem _ (bas ψ V a.1 a.2).2)

/-- The projection of `V` to an indexed line: a coordinate of the isotypic component. -/
def πS (a : Idx ψ V) : V ⟶ summand ψ V a :=
  eigProj (ψ a.1) ((bas ψ V a.1).coord a.2 ∘ₗ (proj (ψ a.1) V).rangeRestrict) (fun k p => by
    have scales : (proj (ψ a.1) V).rangeRestrict (V.ρ k p) =
        ψ a.1 k • (proj (ψ a.1) V).rangeRestrict p := Subtype.ext (proj_ρ _ V k p)
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    rw [scales, map_smul, smul_eq_mul])

include orth in
theorem rr_bas (i i' : I) (n) (r : ℂ) :
    (proj (ψ i') V).rangeRestrict (r • (bas ψ V i n : V)) =
      if same : i = i' then same ▸ (r • bas ψ V i n) else 0 := by
  have image : proj (ψ i') V (bas ψ V i n : V) = if i' = i then (bas ψ V i n : V) else 0 :=
    proj_eig ψ orth i' i _ (eig_of_mem _ (bas ψ V i n).2)
  apply Subtype.ext
  rw [LinearMap.codRestrict_apply, map_smul, image]
  rcases eq_or_ne i i' with same | differ
  · subst same
    simp
  · simp [differ, differ.symm]

include orth in
theorem ιS_πS [DecidableEq (Idx ψ V)] (a b : Idx ψ V) :
    ιS ψ V a ≫ πS ψ V b =
      if same : a = b then eqToHom (congrArg (summand ψ V) same) else 0 := by
  obtain ⟨i, m⟩ := a
  obtain ⟨i', n⟩ := b
  by_cases chars : i = i'
  · subst chars
    by_cases spots : m = n
    · -- equal indices: the coordinate of a basis vector along itself is `1`
      subst spots
      rw [dif_pos rfl, eqToHom_refl]
      refine hom_ext' fun z => ?_
      change ofC _ ((bas ψ V i).coord m
        ((proj (ψ i) V).rangeRestrict (toC _ z • (bas ψ V i m : V)))) = z
      rw [rr_bas ψ orth, dif_pos rfl, map_smul, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      rfl
    · -- two different vectors of one basis
      have apart : (⟨i, m⟩ : Idx ψ V) ≠ ⟨i, n⟩ :=
        fun e => spots (eq_of_heq (Sigma.mk.inj e).2)
      rw [dif_neg apart]
      refine hom_ext' fun z => ?_
      change ofC _ ((bas ψ V i).coord n
        ((proj (ψ i) V).rangeRestrict (toC _ z • (bas ψ V i m : V)))) = 0
      rw [rr_bas ψ orth, dif_pos rfl, map_smul, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, if_neg spots, smul_zero, map_zero]
  · -- two different characters
    have apart : (⟨i, m⟩ : Idx ψ V) ≠ ⟨i', n⟩ := fun e => chars (congrArg Sigma.fst e)
    rw [dif_neg apart]
    refine hom_ext' fun z => ?_
    change ofC _ ((bas ψ V i').coord n
      ((proj (ψ i') V).rangeRestrict (toC _ z • (bas ψ V i m : V)))) = 0
    rw [rr_bas ψ orth, dif_neg chars, map_zero, map_zero]

include complete in
theorem total :
    ∑ a, πS ψ V a ≫ ιS ψ V a = 𝟙 V := by
  refine hom_ext' fun p => ?_
  have apply_sum : ∀ (F : Finset (Idx ψ V)) (φ : Idx ψ V → (V ⟶ V)),
      (∑ a ∈ F, φ a).hom.hom.hom p = ∑ a ∈ F, (φ a).hom.hom.hom p := by
    intro F φ
    induction F using Finset.cons_induction with
    | empty => rfl
    | cons a F' _ ih => rw [Finset.sum_cons, Finset.sum_cons, hom_add_apply, ih]
  have piece : ∀ i : I, ∑ n, (bas ψ V i).coord n ((proj (ψ i) V).rangeRestrict p) •
      (bas ψ V i n : V) = proj (ψ i) V p := by
    intro i
    have expansion :=
      congrArg Subtype.val ((bas ψ V i).sum_repr ((proj (ψ i) V).rangeRestrict p))
    simp only [Submodule.coe_sum, Submodule.coe_smul,
      LinearMap.codRestrict_apply] at expansion
    simp_rw [Module.Basis.coord_apply]
    exact expansion
  rw [apply_sum, Fintype.sum_sigma]
  change ∑ i, ∑ n, (bas ψ V i).coord n ((proj (ψ i) V).rangeRestrict p) •
    (bas ψ V i n : V) = p
  exact (Finset.sum_congr rfl fun i _ => piece i).trans (sum_proj ψ complete V p)

include orth in
/-- The bicone with apex `V` over the family of its indexed lines. -/
def bicone : Bicone (summand ψ V) where
  pt := V
  π := πS ψ V
  ι := ιS ψ V
  ι_π a b := by
    convert ιS_πS ψ orth V a b

include complete orth in
/-- The decomposition of `V` as the direct sum of its indexed lines. -/
def decompIso : V ≅ ⨁ summand ψ V :=
  biproduct.uniqueUpToIso _
    (isBilimitOfTotal (bicone ψ orth V) (total ψ complete V))

end Decomp

include complete in
/-- Every simple representation is the line of some character `ψ i`, up to isomorphism. -/
theorem simple_iso (V : FDRep ℂ G) [Simple V] :
    ∃ i, Nonempty (V ≅ line (ψ i)) := by
  have nontriv : ∃ p : V, p ≠ 0 := by
    by_contra! vanish
    exact id_nonzero V (hom_ext' fun p => vanish p)
  obtain ⟨p, hp⟩ := nontriv
  have component : ∃ i, proj (ψ i) V p ≠ 0 := by
    by_contra! vanish
    refine hp ?_
    calc p = ∑ i, proj (ψ i) V p := (sum_proj ψ complete V p).symm
      _ = 0 := Finset.sum_eq_zero fun i _ => vanish i
  obtain ⟨i, hi⟩ := component
  let incl : line (ψ i) ⟶ V :=
    eigIncl (ψ i) (proj (ψ i) V p) (fun k => ρ_proj (ψ i) V k p)
  have incl_ne : incl ≠ 0 := by
    intro trivial_incl
    refine hi ?_
    have value := congrArg
      (fun φ : line (ψ i) ⟶ V => φ.hom.hom.hom (ofC (ψ i) 1)) trivial_incl
    change toC (ψ i) (ofC (ψ i) 1) • proj (ψ i) V p = 0 at value
    rwa [toC_ofC, one_smul] at value
  haveI := isIso_of_hom_simple incl_ne
  exact ⟨i, ⟨(asIso incl).symm⟩⟩

attribute [local instance]
  fdrepRigid in
include complete orth in
/-- `FDRep ℂ G` is a fusion category as soon as the characters `ψ i` are orthogonal and complete
and the trivial character is among them. -/
theorem isFusion (i₀ : I) (triv : ∀ k, ψ i₀ k = 1) :
    IsFusionCategory ℂ (FDRep ℂ G) where
  finiteDimensional_hom := fun _ _ => inferInstance
  exists_iso_biproduct_simple W :=
    ⟨_, summand ψ W ∘ (Fintype.equivFin (Idx ψ W)).symm, fun _ => line_simple _,
      ⟨decompIso ψ complete orth W ≪≫ biproduct.whiskerEquiv
        (g := summand ψ W ∘ (Fintype.equivFin (Idx ψ W)).symm) (Fintype.equivFin (Idx ψ W))
        (fun a => eqToIso (by simp))⟩⟩
  exists_simple_representatives :=
    ⟨_, fun n => line (ψ ((Fintype.equivFin I).symm n)), fun W _ => by
      obtain ⟨i, hW⟩ := simple_iso ψ complete W
      exact ⟨Fintype.equivFin I i, by simpa using hW⟩⟩
  finrank_end_tensorUnit :=
    ((Linear.homCongr ℂ (lineTrivIso _ triv) (lineTrivIso _ triv)).symm.finrank_eq.trans
      (lineEndEquiv (ψ i₀)).finrank_eq).trans (Module.finrank_self ℂ)

end Rep

namespace MME

open Tw QT.Witnesses.CategoryTheory.Monoidal.Fusion.Witt.Rep

attribute [local instance]
  Abelian.hasFiniteBiproducts

/-- The two-element group, written multiplicatively. -/
abbrev Z2 : Type :=
  Multiplicative (ZMod 2)

/-- The generator of `Z2`. -/
def gen : Z2 :=
  Multiplicative.ofAdd 1

theorem gen_mul_gen :
    gen * gen = 1 := rfl

theorem one_ne_gen :
    (1 : Z2) ≠ gen := by
  decide

theorem gen_inv :
    gen⁻¹ = gen := rfl

theorem z2_cases (k : Z2) :
    k = 1 ∨ k = gen := by
  have listed : (Finset.univ : Finset Z2) = {1, gen} := by decide
  have mem := Finset.mem_univ k
  rw [listed, Finset.mem_insert, Finset.mem_singleton] at mem
  exact mem

theorem sum_z2 {A : Type} [AddCommMonoid A] (f : Z2 → A) :
    ∑ k, f k = f 1 + f gen := by
  have listed : (Finset.univ : Finset Z2) = {1, gen} := by decide
  rw [listed, Finset.sum_pair one_ne_gen]

theorem card_z2 :
    Fintype.card Z2 = 2 := rfl

/-- The characters of `ℤ/2`: `sg 1` is trivial and `sg gen` is the sign. -/
def sg (u : Z2) : Z2 →* ℂ where
  toFun k := if u = gen ∧ k = gen then -1 else 1
  map_one' := by simp [one_ne_gen]
  map_mul' k l := by
    rcases z2_cases k with rfl | rfl <;> rcases z2_cases l with rfl | rfl <;>
      rcases z2_cases u with rfl | rfl <;> simp [gen_mul_gen, one_ne_gen, one_ne_gen.symm]

theorem sg_apply (u k : Z2) :
    sg u k = if u = gen ∧ k = gen then -1 else 1 := rfl

theorem sg_h1 (k : Z2) :
    ∑ u, sg u k⁻¹ = if k = 1 then (Fintype.card Z2 : ℂ) else 0 := by
  rw [sum_z2, card_z2]
  rcases z2_cases k with rfl | rfl <;>
    simp [sg_apply, gen_inv, one_ne_gen, one_ne_gen.symm] <;> norm_num

theorem sg_h2 (u v : Z2) :
    ∑ k, sg u k⁻¹ * sg v k = if u = v then (Fintype.card Z2 : ℂ) else 0 := by
  rw [sum_z2, card_z2]
  rcases z2_cases v with rfl | rfl <;> rcases z2_cases u with rfl | rfl <;>
    simp [sg_apply, gen_inv, one_ne_gen, one_ne_gen.symm] <;> norm_num

/-- The characters of `ℤ/2 × ℤ/2`, each a product of a character in either coordinate. -/
def chi (u : Z2 × Z2) : Z2 × Z2 →* ℂ :=
  (sg u.1).comp (MonoidHom.fst Z2 Z2) * (sg u.2).comp (MonoidHom.snd Z2 Z2)

theorem chi_apply (u k : Z2 × Z2) :
    chi u k = sg u.1 k.1 * sg u.2 k.2 := rfl

theorem chi_h1 (k : Z2 × Z2) :
    ∑ u, chi u k⁻¹ = if k = 1 then (Fintype.card (Z2 × Z2) : ℂ) else 0 := by
  obtain ⟨k₁, k₂⟩ := k
  rcases z2_cases k₂ with rfl | rfl <;> rcases z2_cases k₁ with rfl | rfl <;>
    simp [Fintype.sum_prod_type, Prod.mk_eq_one, sum_z2, card_z2, chi_apply, sg_apply,
      gen_inv, one_ne_gen, one_ne_gen.symm] <;>
    norm_num

theorem chi_h2 (u v : Z2 × Z2) :
    ∑ k, chi u k⁻¹ * chi v k = if u = v then (Fintype.card (Z2 × Z2) : ℂ) else 0 := by
  obtain ⟨u₁, u₂⟩ := u
  obtain ⟨v₁, v₂⟩ := v
  rcases z2_cases u₁ with rfl | rfl <;> rcases z2_cases v₁ with rfl | rfl <;>
    rcases z2_cases u₂ with rfl | rfl <;> rcases z2_cases v₂ with rfl | rfl <;>
    simp [Fintype.sum_prod_type, sum_z2, card_z2, chi_apply, sg_apply,
      gen_inv, one_ne_gen, one_ne_gen.symm] <;>
    norm_num

instance : Fact (gen ^ 2 = 1) where
  out := rfl

/-- First parity element for the toric code, `(gen, 1)`; the second one is `vT = (gen, gen)`. -/
abbrev uT : Z2 × Z2 := (gen, 1)

/-- Second parity element for the toric code, paired with `uT`. -/
abbrev vT : Z2 × Z2 := (gen, gen)

instance : Fact (uT ^ 2 = 1) where
  out := rfl

instance : Fact (vT ^ 2 = 1) where
  out := rfl

/-- Super vector spaces: representations of `ℤ/2`, braided with the Koszul sign. -/
abbrev SV : Type 1 :=
  Tw Z2 gen gen

/-- The toric code as representations of `ℤ/2 × ℤ/2`, where degrees `a` and `c` braid with the
sign `(-1)^{a₁ (c₁ + c₂)}`. -/
abbrev TCat : Type 1 :=
  Tw (Z2 × Z2) uT vT

attribute [local instance]
  fdrepRigid in
instance : IsFusionCategory ℂ SV := isFusion sg sg_h1 sg_h2 1 fun k => by
  simp [sg_apply, one_ne_gen]

attribute [local instance]
  fdrepRigid in
instance : IsFusionCategory ℂ TCat := isFusion chi chi_h1 chi_h2 1 fun k => by
  simp [chi_apply, sg_apply, one_ne_gen]

/-- The odd line: the sign representation of `ℤ/2`. -/
abbrev fer : FDRep ℂ Z2 :=
  line (sg gen)

theorem fer_ρ (p : fer) :
    fer.ρ gen p = -p := by
  have sign : sg gen gen = -1 := (sg_apply gen gen).trans (if_pos ⟨rfl, rfl⟩)
  rw [line_ρ', sign]
  exact neg_one_smul ℂ p

/-- The odd line regarded as an object of `SV`. -/
def ferS : SV := fer

theorem braid_symm (P Q : FDRep ℂ Z2) :
    braid gen gen P Q ≫ braid gen gen Q P = 𝟙 (P ⊗ Q) := by
  have gen_sq : gen ^ 2 = 1 := rfl
  refine tensor_ext fun p q => ?_
  rw [hom_comp_apply, braid_tmul]
  simp only [map_smul, map_sub, map_add, braid_tmul, hom_id_apply, ρ_ρ gen_sq]
  match_scalars
  all_goals ring

/-- The double braiding of `SV` is trivial. -/
theorem sv_symm (P Q : SV) :
    (β_ P Q).hom ≫ (β_ Q P).hom = 𝟙 (P ⊗ Q) :=
  braid_symm P Q

theorem fer_not_iso_unit : IsEmpty (ferS ≅ 𝟙_ SV) := by
  refine ⟨fun iso => ?_⟩
  -- the generator is odd and the unit is even, so the image of the generator is its own negative
  have odd := hom_ρ_apply (X := fer) (Y := 𝟙_ (FDRep ℂ Z2)) iso.hom gen (ofC (sg gen) 1)
  rw [fer_ρ, map_neg] at odd
  change -iso.hom.hom.hom (ofC _ 1) = iso.hom.hom.hom (ofC _ 1) at odd
  have twice : (2 : ℂ) • iso.hom.hom.hom (ofC (sg gen) 1) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp odd.symm
  have killed : iso.hom.hom.hom (ofC (sg gen) 1) = 0 :=
    (smul_eq_zero.mp twice).resolve_left two_ne_zero
  -- going back, the generator itself would have to vanish
  have back := congrArg (fun φ => φ.hom.hom.hom (ofC (sg gen) 1)) iso.hom_inv_id
  change iso.inv.hom.hom.hom (iso.hom.hom.hom (ofC _ 1)) = ofC _ 1 at back
  rw [killed, map_zero] at back
  have scalar := congrArg (toC (sg gen)) back
  exact zero_ne_one (((toC (sg gen)).map_zero).symm.trans (scalar.trans (toC_ofC _ 1)))

/-- The fermion squares to the unit: `f ⊗ f ≅ 𝟙`. -/
def ferSqIso :
    ferS ⊗ ferS ≅ 𝟙_ SV where
  hom :=
    mkHom
      (TensorProduct.lift
        ((LinearMap.mul ℂ ℂ).compl₁₂ (toC (sg gen)) (toC (sg gen))))
      (fun k x => by
        rcases z2_cases k with rfl | rfl
        · simp only [Module.End.one_apply, map_one]
        · refine LinearMap.congr_fun
            (f := (TensorProduct.lift
              ((LinearMap.mul ℂ ℂ).compl₁₂ (toC (sg gen)) (toC (sg gen)))) ∘ₗ
                (fer ⊗ fer).ρ gen)
            (g := TensorProduct.lift
              ((LinearMap.mul ℂ ℂ).compl₁₂ (toC (sg gen)) (toC (sg gen))))
            (TensorProduct.ext' fun p q => ?_) x
          change toC _ (fer.ρ gen p) * toC _ (fer.ρ gen q) = toC _ p * toC _ q
          rw [fer_ρ p, fer_ρ q, map_neg, map_neg, neg_mul_neg])
  inv :=
    mkHom
      (LinearMap.toSpanSingleton ℂ _
        (ofC (sg gen) 1 ⊗ₜ ofC (sg gen) 1))
      (fun k z => by
        rcases z2_cases k with rfl | rfl
        · simp only [Module.End.one_apply, map_one]
        · change (show ℂ from z) • (ofC (sg gen) 1 ⊗ₜ[ℂ] ofC (sg gen) 1) =
            (fer ⊗ fer : FDRep ℂ Z2).ρ gen
              ((show ℂ from z) • (ofC (sg gen) 1 ⊗ₜ[ℂ] ofC (sg gen) 1))
          rw [map_smul]
          change _ =
            (show ℂ from z) • (fer.ρ gen (ofC (sg gen) 1) ⊗ₜ[ℂ] fer.ρ gen (ofC (sg gen) 1))
          rw [fer_ρ, tmul_neg, neg_tmul, neg_neg])
  hom_inv_id := by
    refine tensor_ext (X := fer) (Y := fer) fun p q => ?_
    change (toC (sg gen) p * toC (sg gen) q) • (ofC (sg gen) 1 ⊗ₜ[ℂ] ofC (sg gen) 1) =
      p ⊗ₜ[ℂ] q
    conv_rhs => rw [eq_smul_ofC_one _ p, eq_smul_ofC_one _ q, smul_tmul_smul]
  inv_hom_id := hom_ext' fun (z : ℂ) => by
    change toC (sg gen) (z • ofC (sg gen) 1) * toC (sg gen) (ofC (sg gen) 1) = z
    rw [toC_ofC, mul_one, map_smul, toC_ofC, smul_eq_mul, mul_one]

theorem braiding_fer :
    (β_ ferS ferS).hom = -𝟙 _ := by
  have signed : braid gen gen fer fer = -𝟙 (fer ⊗ fer) := by
    refine tensor_ext fun p q => ?_
    rw [braid_tmul]
    change (2 : ℂ)⁻¹ • (q ⊗ₜ[ℂ] p + q ⊗ₜ[ℂ] fer.ρ gen p + fer.ρ gen q ⊗ₜ[ℂ] p -
      fer.ρ gen q ⊗ₜ[ℂ] fer.ρ gen p) = -(p ⊗ₜ[ℂ] q)
    rw [fer_ρ, fer_ρ, eq_smul_ofC_one _ p, eq_smul_ofC_one _ q]
    simp only [smul_tmul_smul, neg_tmul, tmul_neg]
    module
  exact signed

/-- The bundled fusion category underlying `sVec`. -/
def sVecFus :
    FusionCat.{0, 0, 1} ℂ where
  carrier := SV

/-- The linear form `line ξ ⊗ line ξ' → ℂ` multiplying the two coordinates. -/
def mulC (ξ ξ' : Z2 × Z2 →* ℂ) :
    (line ξ ⊗ line ξ' : FDRep ℂ (Z2 × Z2)) →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (toC ξ) (toC ξ'))

theorem mulC_tmul (ξ ξ' : Z2 × Z2 →* ℂ) (p : line ξ) (q : line ξ') :
    mulC ξ ξ' (p ⊗ₜ q) = toC ξ p * toC ξ' q := rfl

theorem monodromy_line (ξ ξ' : Z2 × Z2 →* ℂ) :
    mulC ξ ξ' ((braid uT vT (line ξ) (line ξ') ≫
        braid uT vT (line ξ') (line ξ)).hom.hom.hom (ofC ξ 1 ⊗ₜ[ℂ] ofC ξ' 1)) =
      (2 : ℂ)⁻¹ * (1 + ξ uT + ξ' vT - ξ uT * ξ' vT) *
        ((2 : ℂ)⁻¹ * (1 + ξ' uT + ξ vT - ξ' uT * ξ vT)) := by
  rw [hom_comp_apply, braid_tmul]
  simp only [map_sub, map_add, map_smul, braid_tmul, mulC_tmul,
    line_ρ, toC_ofC, smul_eq_mul]
  ring

/-- In the toric code, trivial monodromy with `Q` passes along isomorphisms `P ≅ P'`. -/
theorem monodromy_iso_tc {P P' : TCat} (iso : P ≅ P') (Q : TCat)
    (unlinked : (β_ P Q).hom ≫ (β_ Q P).hom = 𝟙 _) :
    (β_ P' Q).hom ≫ (β_ Q P').hom = 𝟙 _ := by
  have slideL : iso.hom ▷ Q ≫ (β_ P' Q).hom = (β_ P Q).hom ≫ Q ◁ iso.hom :=
    BraidedCategory.braiding_naturality_left iso.hom Q
  have slideR : Q ◁ iso.hom ≫ (β_ Q P').hom = (β_ Q P).hom ≫ iso.hom ▷ Q :=
    BraidedCategory.braiding_naturality_right Q iso.hom
  -- it suffices to compare after precomposing with the isomorphism `iso ▷ Q`
  refine (cancel_epi (iso.hom ▷ Q)).1 ?_
  rw [← Category.assoc, slideL, Category.assoc, slideR, ← Category.assoc, unlinked,
    Category.id_comp, Category.comp_id]

theorem tc_nondegenerate (V : TCat) (hV : Simple V)
    (transparent : BraidedCategory.IsTransparent V) :
    Nonempty (V ≅ 𝟙_ TCat) := by
  obtain ⟨u, ⟨iso⟩⟩ := @simple_iso _ _ _ _ _ _ _ chi chi_h1 V hV
  -- transparency forces the monodromy scalar with each character to be `1`
  have scalar : ∀ v, (2 : ℂ)⁻¹ * (1 + chi u uT + chi v vT - chi u uT * chi v vT) *
      ((2 : ℂ)⁻¹ * (1 + chi v uT + chi u vT - chi v uT * chi u vT)) = 1 := by
    intro v
    have unlinked := monodromy_iso_tc iso (show TCat from line (chi v)) (transparent _)
    have fixed : (braid uT vT (line (chi u)) (line (chi v)) ≫
        braid uT vT (line (chi v)) (line (chi u))).hom.hom.hom
          (ofC (chi u) 1 ⊗ₜ[ℂ] ofC (chi v) 1) = ofC (chi u) 1 ⊗ₜ[ℂ] ofC (chi v) 1 :=
      congrArg (fun φ => φ.hom.hom.hom (ofC (chi u) 1 ⊗ₜ[ℂ] ofC (chi v) 1)) unlinked
    have value := congrArg (mulC (chi u) (chi v)) fixed
    rw [monodromy_line, mulC_tmul, toC_ofC, toC_ofC, mul_one] at value
    exact value
  have m₁ := scalar (gen, 1)
  have m₂ := scalar (1, gen)
  obtain ⟨u₁, u₂⟩ := u
  rcases z2_cases u₁ with rfl | rfl <;> rcases z2_cases u₂ with rfl | rfl
  · exact ⟨iso ≪≫ lineTrivIso _ fun k => by simp [chi_apply, sg_apply, one_ne_gen]⟩
  all_goals simp [chi_apply, sg_apply, one_ne_gen, one_ne_gen.symm] at m₁ m₂
  all_goals revert m₁ m₂; norm_num

/-- The bundled fusion category underlying the toric code. -/
def toricCodeFus :
    FusionCat.{0, 0, 1} ℂ where
  carrier := TCat

/-- The toric code `Z(Vec_{ℤ/2})` as a nondegenerate braided fusion category: the underlying
category is `Rep(ℤ/2 × ℤ/2)`, braided by the bicharacter `(-1)^{a₁ (c₁ + c₂)}`. -/
def toricCode :
    NondegenerateBraidedFusionCat.{0, 0, 1} ℂ where
  toFusionCat := toricCodeFus
  braided :=
    inferInstanceAs (BraidedCategory TCat)
  nondegenerate := tc_nondegenerate

end MME

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.Witt

universe w u

open CategoryTheory MonoidalCategory
open Limits TensorProduct

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.Witt

section ZeroCategory

open MonoidalLeftAction MonoidalRightAction
open BimoduleAction ZeroObject

/-- The category with a single object and a single morphism, i.e. the zero category. -/
def Pt : Type := PUnit

/-- The object of `Pt`. -/
def pt : Pt := PUnit.unit

instance : Category.{0} Pt where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance : Preadditive Pt where
  homGroup _ _ :=
    inferInstanceAs (AddCommGroup PUnit)
  add_comp := by intros; rfl
  comp_add := by intros; rfl

instance : Linear ℚ Pt where
  homModule _ _ :=
    inferInstanceAs (Module ℚ PUnit)
  smul_comp := by intros; rfl
  comp_smul := by intros; rfl

instance :
    MonoidalCategory Pt where
  tensorObj _ _ := PUnit.unit
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  tensorUnit := PUnit.unit
  associator _ _ _ :=
    ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  leftUnitor _ :=
    ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  rightUnitor _ :=
    ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

instance :
    MonoidalPreadditive Pt where

instance :
    MonoidalLinear ℚ Pt where

/-- Objects of `Pt` are zero objects. -/
theorem isZero_pt (P : Pt) : IsZero P where
  unique_to _ := ⟨⟨⟨PUnit.unit⟩, fun _ => rfl⟩⟩
  unique_from _ := ⟨⟨⟨PUnit.unit⟩, fun _ => rfl⟩⟩

instance :
    BimoduleAction Pt Pt Pt where
  middleAssoc _ _ _ :=
    ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  middleAssoc_naturality_left := by
    intros; rfl
  middleAssoc_naturality_mid := by
    intros; rfl
  middleAssoc_naturality_right := by
    intros; rfl
  pentagon_left := by intros; rfl
  pentagon_right := by intros; rfl
  triangle_left := by intros; rfl
  triangle_right := by intros; rfl

instance :
    HasFiniteBiproducts Pt where
  out _ := ⟨fun _ => HasBiproduct.mk
    { bicone :=
        { pt := pt
          π := fun _ => PUnit.unit
          ι := fun _ => PUnit.unit
          ι_π := by intros; rfl }
      isBilimit :=
        { isLimit := { lift := fun _ => PUnit.unit }
          isColimit :=
            { desc := fun _ => PUnit.unit } } }⟩

instance :
    IsIdempotentComplete Pt :=
  ⟨fun P _ _ => ⟨P, PUnit.unit, PUnit.unit, rfl, rfl⟩⟩

/-- The bicone on no objects whose cone point is `P`. -/
def emptyBicone (P : Pt) :
    Bicone (Fin.elim0 : Fin 0 → Pt) where
  pt := P
  π n := n.elim0
  ι n := n.elim0
  ι_π n := n.elim0

/-- Objects of `Pt` are semisimple, being direct sums of no simple objects. -/
theorem isSemisimpleObject_pt (P : Pt) :
    IsSemisimpleObject P :=
  ⟨0, Fin.elim0, emptyBicone P, fun n => n.elim0,
    ⟨{ isLimit := { lift := fun _ => PUnit.unit }
       isColimit := { desc := fun _ => PUnit.unit } }⟩,
    ⟨Iso.refl _⟩⟩

instance :
    IsSemisimpleBimoduleCategory ℚ Pt Pt Pt where
  isSemisimpleLeftModuleCategory :=
    { isSemisimpleObject := fun P => isSemisimpleObject_pt P
      comp_ne_zero := fun nonzero _ => absurd rfl nonzero
      add_actionHomLeft := by
        intros; rfl
      smul_actionHomLeft := by
        intros; rfl
      actionHomRight_add := by
        intros; rfl
      actionHomRight_smul := by
        intros; rfl }
  isSemisimpleRightModuleCategory :=
    { isSemisimpleObject := fun P => isSemisimpleObject_pt P
      comp_ne_zero := fun nonzero _ => absurd rfl nonzero
      add_actionHomLeft := by
        intros; rfl
      smul_actionHomLeft := by
        intros; rfl
      actionHomRight_add := by
        intros; rfl
      actionHomRight_smul := by
        intros; rfl }

/-- The `Pt`-balanced functor `Pt × Pt → Pt` of the regular bimodule. -/
def ptBalanced :
    BalancedFunctor ℚ Pt Pt Pt Pt where
  functor :=
    (Functor.const Pt).obj ((Functor.const Pt).obj pt)
  additive := ⟨by intros; rfl⟩
  linear := ⟨by intros; rfl⟩
  additive_obj _ := ⟨by intros; rfl⟩
  linear_obj _ := ⟨by intros; rfl⟩
  balancing _ _ _ :=
    ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  naturality_left := by intros; rfl
  naturality_mid := by intros; rfl
  naturality_right := by intros; rfl
  balancing_assoc := by intros; rfl
  balancing_unit := by intros; rfl

/-- The left `Pt`-linear structure carried by any endofunctor of `Pt`. -/
abbrev ptLeftLinear (T : Pt ⥤ Pt) :
    T.LeftLinear Pt where
  μₗ _ _ := PUnit.unit
  δₗ _ _ := PUnit.unit
  μₗ_naturality_left := by
    intros; rfl
  μₗ_naturality_right := by
    intros; rfl
  μₗ_associativity := by intros; rfl
  μₗ_unitality := by intros; rfl
  δₗ_naturality_left := by
    intros; rfl
  δₗ_naturality_right := by
    intros; rfl
  δₗ_associativity := by intros; rfl
  δₗ_unitality_inv := by intros; rfl
  μₗ_comp_δₗ := by intros; rfl
  δₗ_comp_μₗ := by intros; rfl

/-- The right `Pt`-linear structure carried by any endofunctor of `Pt`. -/
abbrev ptRightLinear (T : Pt ⥤ Pt) :
    T.RightLinear Pt where
  μᵣ _ _ := PUnit.unit
  δᵣ _ _ := PUnit.unit
  μᵣ_naturality_left := by
    intros; rfl
  μᵣ_naturality_right := by
    intros; rfl
  μᵣ_associativity := by intros; rfl
  μᵣ_unitality := by intros; rfl
  δᵣ_naturality_left := by
    intros; rfl
  δᵣ_naturality_right := by
    intros; rfl
  δᵣ_associativity := by intros; rfl
  δᵣ_unitality_inv := by intros; rfl
  μᵣ_comp_δᵣ := by intros; rfl
  δᵣ_comp_μᵣ := by intros; rfl

/-- `Pt` is the relative tensor product `Pt ⊠_Pt Pt`, by way of `ptBalanced`. -/
def ptRelativeTensor :
    ptBalanced.BimoduleRelativeTensor Pt Pt Pt where
  leftLinear _ := ptLeftLinear _
  rightLinear _ := ptRightLinear _
  leftLinear_naturality := by
    intros; rfl
  rightLinear_naturality := by
    intros; rfl
  leftLinear_balancing := by
    intros; rfl
  rightLinear_balancing := by
    intros; rfl
  middle := by intros; rfl
  exists_factor _ _ _ _ _ _ B := by
    have := B.additive_obj pt
    have vanish : IsZero ((B.functor.obj pt).obj pt) := by
      rw [IsZero.iff_id_eq_zero, ← (B.functor.obj pt).map_id]
      exact (B.functor.obj pt).map_zero pt pt
    refine ⟨(Functor.const Pt).obj ((B.functor.obj pt).obj pt),
      ⟨fun {_ _ _ _} => vanish.eq_of_src _ _⟩, ⟨fun {_ _} _ _ => vanish.eq_of_src _ _⟩,
      NatIso.ofComponents
        (fun _ => NatIso.ofComponents
          (fun _ => Iso.refl _) (fun _ => vanish.eq_of_src _ _))
        (fun _ => NatTrans.ext (funext fun _ => vanish.eq_of_src _ _)),
      fun _ _ _ => vanish.eq_of_src _ _⟩
  existsUnique_hom _ _ _ _ _ _ T _ _ _ _ _ _ _ := by
    have vanish : ∀ P : Pt, IsZero (T.obj P) := fun P => T.map_isZero (isZero_pt P)
    exact ⟨{ app := fun _ => 0, naturality := fun P _ _ => (vanish P).eq_of_src _ _ },
      fun _ _ => (vanish _).eq_of_src _ _,
      fun _ _ => NatTrans.ext (funext fun P => (vanish P).eq_of_src _ _)⟩

/-- The regular bimodule `Pt` over the zero category, bundled as an invertible bimodule
category. -/
def ptPicard :
    PicardObj.{0, 0, 0, 0, 0} ℚ Pt where
  carrier := Pt
  isInvertibleBimodule :=
    ⟨Pt, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance,
      ptBalanced, ptBalanced, inferInstance,
      ⟨ptRelativeTensor⟩, ⟨ptRelativeTensor⟩⟩

section
universe v₂ u₂

variable
  (M : PicardObj.{0, 0, 0, v₂, u₂} ℚ Pt)

/-- An invertible bimodule over the zero category has only zero objects: `x` is isomorphic to
`𝟙 ⊙ₗ x`, whose identity is `0 ⊵ₗ x`, and this vanishes because the action is bilinear. -/
theorem picardObj_isZero (x : M.carrier) :
    IsZero x := by
  suffices unit_zero : IsZero (𝟙_ Pt ⊙ₗ x) from unit_zero.of_iso (λₗ x).symm
  have killed : ((0 : 𝟙_ Pt ⟶ 𝟙_ Pt) ⊵ₗ x) = 0 := by
    simpa using IsLinearLeftAction.add_actionHomLeft (k := ℚ) (0 : 𝟙_ Pt ⟶ 𝟙_ Pt) 0 x
  rw [IsZero.iff_id_eq_zero]
  rw [← MonoidalLeftAction.id_actionHomLeft]
  exact killed

/-- Over the zero category, all invertible bimodule categories are equivalent to one another. -/
theorem picardObj_bimoduleEquivalent
    (L : PicardObj.{0, 0, 0, v₂, u₂} ℚ Pt) :
    M.BimoduleEquivalent L := by
  -- parallel morphisms agree on both sides, so every coherence condition is automatic
  have eqM {a b : M.carrier} (f g : a ⟶ b) : f = g := (picardObj_isZero M a).eq_of_src f g
  have eqL {a b : L.carrier} (f g : a ⟶ b) : f = g := (picardObj_isZero L a).eq_of_src f g
  let Φ : M.carrier ⥤ L.carrier := (Functor.const M.carrier).obj 0
  have equiv : Φ.IsEquivalence :=
    { faithful := ⟨fun {_ _} _ _ _ => eqM _ _⟩
      full := ⟨fun {_ _} _ => ⟨0, eqL _ _⟩⟩
      essSurj := ⟨fun n => ⟨0, ⟨(picardObj_isZero L _).iso (picardObj_isZero L n)⟩⟩⟩ }
  let leftStr : Φ.LeftLinear Pt :=
    { μₗ := fun _ _ => 0
      δₗ := fun _ _ => 0
      μₗ_naturality_left := by intros; exact eqL _ _
      μₗ_naturality_right := by intros; exact eqL _ _
      μₗ_associativity := by intros; exact eqL _ _
      μₗ_unitality := by intros; exact eqL _ _
      δₗ_naturality_left := by intros; exact eqL _ _
      δₗ_naturality_right := by intros; exact eqL _ _
      δₗ_associativity := by intros; exact eqL _ _
      δₗ_unitality_inv := by intros; exact eqL _ _
      μₗ_comp_δₗ := by intros; exact eqL _ _
      δₗ_comp_μₗ := by intros; exact eqL _ _ }
  let rightStr : Φ.RightLinear Pt :=
    { μᵣ := fun _ _ => 0
      δᵣ := fun _ _ => 0
      μᵣ_naturality_left := by intros; exact eqL _ _
      μᵣ_naturality_right := by intros; exact eqL _ _
      μᵣ_associativity := by intros; exact eqL _ _
      μᵣ_unitality := by intros; exact eqL _ _
      δᵣ_naturality_left := by intros; exact eqL _ _
      δᵣ_naturality_right := by intros; exact eqL _ _
      δᵣ_associativity := by intros; exact eqL _ _
      δᵣ_unitality_inv := by intros; exact eqL _ _
      μᵣ_comp_δᵣ := by intros; exact eqL _ _
      δᵣ_comp_μᵣ := by intros; exact eqL _ _ }
  exact ⟨Φ, ⟨fun {_ _} _ _ => eqL _ _⟩, leftStr, rightStr, equiv, fun _ _ _ => eqL _ _⟩

end

instance :
    Subsingleton
      (Quot (PicardObj.BimoduleEquivalent.{0, 0, 0, 0, 0} (k := ℚ) (C := Pt))) :=
  ⟨by
    rintro ⟨P⟩ ⟨Q⟩
    exact Quot.sound (picardObj_bimoduleEquivalent P Q)⟩

end ZeroCategory

section Models

/-- A non-degenerate braided fusion category of rank four: the toric code `Z(Vec_{ℤ/2})`, realised
as `Rep(ℤ/2 × ℤ/2)` over `ℂ` and braided by the bicharacter `(-1)^{a₁ (c₁ + c₂)}`. Each of its
non-trivial simples `e`, `m`, `f` has a non-trivial double braiding with some simple object
(EGNO §8.27.1, RW Def 6.3). -/
def toricCodeNondegenerate :
    NondegenerateBraidedFusionCat.{0, 0, 1} ℂ :=
  MME.toricCode

end Models

end Monoidal.Fusion.Witt

end QT.Witnesses.CategoryTheory
