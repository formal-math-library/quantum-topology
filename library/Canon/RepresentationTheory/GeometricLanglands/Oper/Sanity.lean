import Canon.RepresentationTheory.GeometricLanglands.Oper
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Given_0514bca8

namespace GivenExample

def target : Prop :=
    ∃ (A : Type)
      (Γ : Type)
      (inst2 : Group.{0} A)
      (inst3 : Group.{0} Γ)
      (s : CentralGroupExtension.{0} A Γ),
      Nontrivial.{0} A ∧
      Nontrivial.{0} Γ ∧
      Nontrivial.{0} (CentralGroupExtension.carrier.{0} s) ∧
      (letI : Group s.carrier := s.group;
        ¬ ∃ (σ : Γ →* s.carrier), ∀ (g : Γ), s.ext.rightHom (σ g) = g)

end GivenExample

namespace GivenExampleSol

/-- The inclusion `ZMod 2 →+ ZMod 4`, `x ↦ 2x`. -/
def inlAdd : ZMod 2 →+ ZMod 4 where
  toFun x := if x = 0 then 0 else 2
  map_zero' := by decide
  map_add' := by decide

/-- The reduction `ZMod 4 →+ ZMod 2`. -/
def rightAdd : ZMod 4 →+ ZMod 2 where
  toFun x := if x = 0 ∨ x = 2 then 0 else 1
  map_zero' := by decide
  map_add' := by decide

/-- The extension `1 → ℤ/2 → ℤ/4 → ℤ/2 → 1`. -/
def ext : GroupExtension (Multiplicative (ZMod 2)) (Multiplicative (ZMod 4))
    (Multiplicative (ZMod 2)) where
  inl := AddMonoidHom.toMultiplicative inlAdd
  rightHom := AddMonoidHom.toMultiplicative rightAdd
  inl_injective := by decide
  range_inl_eq_ker_rightHom := by
    ext x
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
    revert x
    decide
  rightHom_surjective := by decide

/-- The central extension `1 → ℤ/2 → ℤ/4 → ℤ/2 → 1`. -/
def cext : CentralGroupExtension (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) where
  carrier := Multiplicative (ZMod 4)
  ext := ext
  inl_mem_center _ := Subgroup.mem_center_iff.mpr (fun _ => mul_comm _ _)

theorem nontrivial_two : Nontrivial (Multiplicative (ZMod 2)) :=
  ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩

theorem nontrivial_four : Nontrivial (Multiplicative (ZMod 4)) :=
  ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩

/-- No element of `ℤ/4` lying over the generator of `ℤ/2` is killed by `2`. -/
theorem no_section_elt :
    ∀ x : Multiplicative (ZMod 4), ext.rightHom x = Multiplicative.ofAdd 1 → x * x ≠ 1 := by
  decide

/-- The extension `1 → ℤ/2 → ℤ/4 → ℤ/2 → 1` does not split. -/
theorem not_split : ¬ ∃ σ : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4),
    ∀ g : Multiplicative (ZMod 2), ext.rightHom (σ g) = g := by
  rintro ⟨σ, hσ⟩
  have h1 := hσ (Multiplicative.ofAdd 1)
  have h2 : σ (Multiplicative.ofAdd 1) * σ (Multiplicative.ofAdd 1) = 1 := by
    rw [← map_mul]
    have : (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) = 1 := by
      decide
    rw [this, map_one]
  exact no_section_elt _ h1 h2

end GivenExampleSol

theorem GivenExample.solution : GivenExample.target :=
  ⟨Multiplicative (ZMod 2), Multiplicative (ZMod 2), inferInstance, inferInstance,
    GivenExampleSol.cext, GivenExampleSol.nontrivial_two, GivenExampleSol.nontrivial_two, GivenExampleSol.nontrivial_four,
    GivenExampleSol.not_split⟩

end Given_0514bca8

universe u

open CategoryTheory CartesianMonoidalCategory PowerSeries

namespace Derivation.ConnOmegaTwist

variable {k A Ω : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup Ω] [Module A Ω]
  [Module k Ω] {Λ : Type*} [AddCommGroup Λ] {d : Derivation k A Ω} {ρ : Λ →+ ℤ}

/-- Any two frames of `ω` differ by a unit: `e = u e₀`. -/
theorem exists_unit_frame (e₀ e : A ≃ₗ[A] Ω) :
    ∃ u : Aˣ, e = (LinearEquiv.smulOfUnit u).trans e₀ := by
  have h : ∀ (f : A ≃ₗ[A] Ω) (a : A), f a = a • f 1 := fun f a => by
    simpa using _root_.map_smul f a 1
  refine ⟨⟨e₀.symm (e 1), e.symm (e₀ 1), ?_, ?_⟩, ?_⟩
  · apply e₀.injective
    rw [mul_comm, h e₀ (_ * _), mul_smul, ← h e₀, e₀.apply_symm_apply, ← h e, e.apply_symm_apply]
  · apply e.injective
    rw [mul_comm, h e (_ * _), mul_smul, ← h e, e.apply_symm_apply, ← h e₀, e₀.apply_symm_apply]
  · apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext_ring
    change e 1 = e₀ (e₀.symm (e 1) • (1 : A))
    rw [smul_eq_mul, mul_one, e₀.apply_symm_apply]

/-- `Conn_H(ω^ρ̌)` is a torsor under `𝔥 ⊗ Ω`: the difference of two connections is a single
`𝔥`-valued form, the same in every frame. -/
theorem conn_sub_eq (c₁ c₂ : d.ConnOmegaTwist ρ) (e₀ e : A ≃ₗ[A] Ω) :
    c₁.conn e - c₂.conn e = c₁.conn e₀ - c₂.conn e₀ := by
  obtain ⟨u, rfl⟩ := exists_unit_frame e₀ e
  ext l
  simp only [AddMonoidHom.sub_apply, conn_smul]
  abel

/-- When `ω` is trivial (`Ω = A`, e.g. the formal disc with `ω_D = k⟦t⟧ dt`), `Conn_H(ω^ρ̌)` is
nonempty: `conn e = ρ̌ ⊗ dlog (e 1)`. -/
theorem nonempty_of_trivial (d : Derivation k A A) (ρ : Λ →+ ℤ) :
    Nonempty (d.ConnOmegaTwist ρ) := by
  have hA : ∀ (f : A ≃ₗ[A] A) (a : A), f a = a * f 1 := fun f a => by
    simpa using _root_.map_smul f a 1
  have key : ∀ e : A ≃ₗ[A] A, IsUnit (e 1) := fun e =>
    ⟨⟨e 1, e.symm 1, by rw [mul_comm, ← hA e (e.symm 1), e.apply_symm_apply],
      by rw [← hA e (e.symm 1), e.apply_symm_apply]⟩, rfl⟩
  refine ⟨⟨fun e => (zmultiplesHom A (Ring.inverse (e 1) * d (e 1))).comp ρ, fun u e l => ?_⟩⟩
  obtain ⟨v, hv⟩ := key e
  have h1 : ((LinearEquiv.smulOfUnit u).trans e) 1 = ↑(u * v) := by
    change e (u • (1 : A)) = _
    simp only [Units.smul_def, smul_eq_mul, mul_one]
    rw [hA e, ← hv, Units.val_mul]
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, zmultiplesHom_apply, h1, ← hv,
    Ring.inverse_unit]
  rw [← smul_add]
  congr 1
  have hu : (↑u⁻¹ : A) * ↑u = 1 := Units.inv_mul u
  have hv' : (↑v⁻¹ : A) * ↑v = 1 := Units.inv_mul v
  rw [mul_inv_rev, Units.val_mul, Units.val_mul, Derivation.leibniz]
  simp only [smul_eq_mul]
  linear_combination (↑v⁻¹ * d ↑v) * hu + (↑u⁻¹ * d ↑u) * hv'

end Derivation.ConnOmegaTwist

/-- `ρ̌ = 2` on the character lattice `ℤ` of `G_m`. -/
def rhoCheckTwo : ℤ →+ ℤ := zmultiplesHom ℤ 2

/-- The unit `1 + t` of `ℚ⟦t⟧`. -/
noncomputable def unitOneAddX : ℚ⟦X⟧ˣ :=
  ⟨1 + X, invOfUnit (1 + X) 1, mul_invOfUnit _ _ (by simp), invOfUnit_mul _ _ (by simp)⟩

/-- On the formal disc, for `ρ̌ = 2`: if `∇ (dt)^ρ̌` is flat then the connection form of `∇` in the
frame `(1 + t) dt` is `ρ̌ ⊗ dlog(1 + t) = 2 dt / (1 + t)`. -/
theorem connOmegaTwist_disc_oneAddX (c : (derivative ℚ).ConnOmegaTwist rhoCheckTwo)
    (h : c.conn (LinearEquiv.refl ℚ⟦X⟧ ℚ⟦X⟧) = 0) :
    c.conn ((LinearEquiv.smulOfUnit unitOneAddX).trans (LinearEquiv.refl ℚ⟦X⟧ ℚ⟦X⟧)) 1 =
      2 * ↑unitOneAddX⁻¹ := by
  rw [c.conn_smul, h]
  simp [rhoCheckTwo, unitOneAddX]

section SquaringPushout

variable (M : Type*) [CommMonoid M] {Z : Type*} [CommGroup Z] (α : rootsOfUnity 2 M →* Z)

/-- The pushout square commutes: `[α ζ, 1] = [1, ζ]` in `Z̃` for `ζ ∈ μ₂`. -/
theorem squaringPushout_inl_apply_eq_inr (ζ : rootsOfUnity 2 M) :
    SquaringPushout.inl M α (α ζ) = SquaringPushout.inr M α ζ := by
  change (QuotientGroup.mk _ : SquaringPushout M α) = QuotientGroup.mk _
  rw [QuotientGroup.eq]
  refine ⟨ζ⁻¹, Prod.ext ?_ ?_⟩ <;> simp

/-- Exactness on the left: `Z → Z̃` is injective. -/
theorem squaringPushout_inl_injective : Function.Injective (SquaringPushout.inl M α) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro z hz
  rw [MonoidHom.mem_ker] at hz
  change (QuotientGroup.mk ((z, 1) : Z × Mˣ) : SquaringPushout M α) = 1 at hz
  rw [QuotientGroup.eq_one_iff] at hz
  obtain ⟨ζ, hζ⟩ := hz
  have h1 := congrArg Prod.fst hζ
  have h2 := congrArg Prod.snd hζ
  simp only [MonoidHom.prod_apply, MonoidHom.coe_comp, Function.comp_apply, invMonoidHom_apply,
    Subgroup.coe_subtype] at h1 h2
  have hζ1 : ζ = 1 := inv_eq_one.mp (Subtype.ext h2)
  rw [hζ1, map_one] at h1
  exact Subgroup.mem_bot.mpr h1.symm

/-- The morphism of sequences: `Z → Z̃ → G_m` is trivial and `G_m → Z̃ → G_m` is squaring. -/
theorem squaringPushout_proj_comp :
    (SquaringPushout.proj M α).comp (SquaringPushout.inl M α) = 1 ∧
      (SquaringPushout.proj M α).comp (SquaringPushout.inr M α) = powMonoidHom 2 := by
  refine ⟨?_, ?_⟩
  · ext
    simp [SquaringPushout.proj, SquaringPushout.inl]
  · ext
    rfl

/-- Over `ℂ` the sequence `0 → Z → Z̃ → G_m → 0` is exact on the right. -/
theorem squaringPushout_proj_surjective_complex (α : rootsOfUnity 2 ℂ →* Z) :
    Function.Surjective (SquaringPushout.proj ℂ α) := by
  intro m
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (m : ℂ) two_pos
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact m.ne_zero (by rw [← hw]; simp)
  refine ⟨SquaringPushout.inr ℂ α (Units.mk0 w hw0), Units.ext ?_⟩
  change ((Units.mk0 w hw0) ^ 2 : ℂˣ).val = m
  simp [hw]

/-- Exactness in the middle: `ker (Z̃ → G_m) = Z`, i.e. the relation is exactly the antidiagonal. -/
theorem squaringPushout_ker_proj_eq_range_inl :
    (SquaringPushout.proj M α).ker = (SquaringPushout.inl M α).range := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H p =>
    obtain ⟨z, m⟩ := p
    constructor
    · intro h
      have hm : m ^ 2 = 1 := h
      have hmem : m ∈ rootsOfUnity 2 M := (mem_rootsOfUnity 2 m).mpr hm
      refine ⟨z * α ⟨m, hmem⟩, ?_⟩
      change (QuotientGroup.mk _ : SquaringPushout M α) = QuotientGroup.mk _
      rw [QuotientGroup.eq]
      have hinv : m⁻¹ = m := by
        rw [_root_.inv_eq_iff_mul_eq_one, ← sq, hm]
      have hζ : (⟨m, hmem⟩ : rootsOfUnity 2 M)⁻¹ = ⟨m, hmem⟩ := Subtype.ext hinv
      refine ⟨⟨m, hmem⟩, Prod.ext ?_ ?_⟩
      · have h2 : (α ⟨m, hmem⟩)⁻¹ = α ⟨m, hmem⟩ := by rw [← map_inv, hζ]
        simp [h2]
      · simp [hinv]
    · rintro ⟨z', hz'⟩
      rw [MonoidHom.mem_ker, ← hz']
      exact one_pow 2

end SquaringPushout

namespace AlgebraicGeometry.Scheme.TorsorLift

variable {S : Scheme.{u}}

/-- Along the identity, every torsor lifts to itself. -/
theorem nonempty_id {Λ P : Over S} [GrpObj Λ] [RightActObj Λ P] (h : IsTorsor Λ P) :
    Nonempty (TorsorLift (𝟙 Λ) P) :=
  ⟨{ tot := P, isTorsor := h, toBase := 𝟙 P, act_comp := fun x b => by simp }⟩

/-- Lifts compose: a lift along `ψ` of a lift along `φ` is a lift along `ψ ≫ φ`. -/
theorem nonempty_comp {Λ₀ Λ₁ Λ₂ : Over S} [GrpObj Λ₀] [GrpObj Λ₁] [GrpObj Λ₂] (ψ : Λ₀ ⟶ Λ₁)
    [IsMonHom ψ] (φ : Λ₁ ⟶ Λ₂) [IsMonHom φ] (P : Over S) [RightActObj Λ₂ P] (Q : TorsorLift φ P)
    (R : TorsorLift ψ Q.tot) :
    Nonempty (TorsorLift (ψ ≫ φ) P) :=
  ⟨{ tot := R.tot, isTorsor := R.isTorsor, toBase := R.toBase ≫ Q.toBase,
     act_comp := fun x b => calc
       _ = ((lift x b ≫ RightActObj.act) ≫ R.toBase) ≫ Q.toBase := (Category.assoc _ _ _).symm
       _ = (lift (x ≫ R.toBase) (b ≫ ψ) ≫ RightActObj.act) ≫ Q.toBase := by rw [R.act_comp]
       _ = lift ((x ≫ R.toBase) ≫ Q.toBase) ((b ≫ ψ) ≫ φ) ≫ RightActObj.act := Q.act_comp _ _
       _ = _ := by simp only [Category.assoc] }⟩

/-- Agreement with Canon's `InducedTorsor`: when `P` is a `Λ₂`-torsor, a lifting `Q` of `P` along
`φ` exhibits `P` as the torsor `Q ×^{Λ₁} Λ₂` induced from `Q`, with `incl := toBase`. -/
def toInducedTorsor {Λ₁ Λ₂ : Over S} [GrpObj Λ₁] [GrpObj Λ₂] {φ : Λ₁ ⟶ Λ₂} [IsMonHom φ]
    {P : Over S} [RightActObj Λ₂ P] (hP : IsTorsor Λ₂ P) (Q : TorsorLift φ P) :
    letI := Q.isTorsor
    InducedTorsor φ Q.tot :=
  letI := Q.isTorsor
  { obj := P, isTorsor := hP, incl := Q.toBase, act_comp := Q.act_comp }

section Groupoid

variable {Λ₁ Λ₂ : Over S} [GrpObj Λ₁] [GrpObj Λ₂] {φ : Λ₁ ⟶ Λ₂} [IsMonHom φ] {P : Over S}
  [RightActObj Λ₂ P]

/-- The identity of a lifting `Q` is the identity of the torsor `Q`. -/
theorem id_hom (Q : TorsorLift φ P) : (𝟙 Q : Q ⟶ Q).hom = 𝟙 Q.tot := rfl

/-- Composition of morphisms of liftings is composition of the maps of torsors. -/
theorem comp_hom {Q Q' Q'' : TorsorLift φ P} (f : Q ⟶ Q') (g : Q' ⟶ Q'') :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- The tautological lifting of a `Λ`-torsor `P` along `𝟙 Λ`: `Q = P`, `toBase = 𝟙 P`. -/
def taut {Λ : Over S} [GrpObj Λ] [RightActObj Λ P] (h : IsTorsor Λ P) :
    TorsorLift (𝟙 Λ) P :=
  { tot := P, isTorsor := h, toBase := 𝟙 P, act_comp := fun x b => by simp }

/-- Automorphisms of a lifting are `ker φ`-valued: lifting along the identity, the tautological
lifting has only the identity automorphism (`hom_toBase` forces `hom = 𝟙`). -/
theorem subsingleton_hom_self_id {Λ : Over S} [GrpObj Λ] [RightActObj Λ P] (h : IsTorsor Λ P) :
    Subsingleton (taut h ⟶ taut h) := by
  constructor
  intro f g
  apply TorsorLift.Hom.ext
  have hf := f.hom_toBase
  have hg := g.hom_toBase
  simp only [taut, Category.comp_id] at hf hg
  rw [hf, hg]

end Groupoid

end AlgebraicGeometry.Scheme.TorsorLift

/-- For trivial `Z`, every functor to central extensions is a `Z`-functor. -/
theorem zFunctor_of_unit {A Γ : Type u} [Group A] [Group Γ] {C : Type*} [Category C]
    (act : PUnit.{u + 1} →* End (𝟭 C)) (ζ : PUnit.{u + 1} →* Γ)
    (obj : C → CentralGroupExtension A Γ)
    (map : ∀ {c d : C}, (c ⟶ d) → (obj c).ext.Equiv (obj d).ext)
    (map_id : ∀ (c : C) (x : (obj c).carrier), map (𝟙 c) x = x)
    (map_comp : ∀ {c d e : C} (f : c ⟶ d) (g : d ⟶ e) (x : (obj c).carrier),
      map (f ≫ g) x = map g (map f x)) :
    ∃ F : ZFunctor C act ζ, F.obj = obj := by
  refine ⟨⟨obj, map, map_id, map_comp, fun c z zhat x h => ?_⟩, rfl⟩
  have hz : z = 1 := Subsingleton.elim _ _
  subst hz
  have hzhat : zhat ∈ (obj c).ext.rightHom.ker := by rw [MonoidHom.mem_ker, h, map_one]
  rw [← (obj c).ext.range_inl_eq_ker_rightHom] at hzhat
  obtain ⟨a, rfl⟩ := hzhat
  rw [← Subgroup.mem_center_iff.mp ((obj c).inl_mem_center a) x, mul_inv_cancel_right,
    map_one]
  exact map_id c x

/-- A group `E` as the central extension of `E ⧸ Z(E)` by `Z(E)`. -/
def centerExtension (E : Type) [Group E] :
    CentralGroupExtension (Subgroup.center E) (E ⧸ Subgroup.center E) where
  carrier := E
  ext :=
    { inl := (Subgroup.center E).subtype
      rightHom := QuotientGroup.mk' _
      inl_injective := Subgroup.subtype_injective _
      range_inl_eq_ker_rightHom := by rw [Subgroup.range_subtype, QuotientGroup.ker_mk']
      rightHom_surjective := QuotientGroup.mk'_surjective _ }
  inl_mem_center a := by simp [a.2]

/-- A commutative monoid `M` acts on the identity functor of `SingleObj M` by composition: the
action is natural because `M` is commutative. -/
def singleObjCentreAct (M : Type) [CommMonoid M] : M →* End (𝟭 (SingleObj M)) where
  toFun m :=
    { app _ := SingleObj.toEnd M m
      naturality _ _ f := mul_comm m f }
  map_one' := NatTrans.ext (funext fun _ => rfl)
  map_mul' m n := NatTrans.ext (funext fun _ => map_mul (SingleObj.toEnd M) m n)

/-- The `Z`-structure is not forgettable: for `D₄ → D₄ ⧸ Z(D₄)` and `ζ` hitting the class of a
reflection, a `Z`-functor cannot send the generator of `Z = ℤ` to the identity of `D₄`. -/
theorem not_zFunctor_dihedral_trivial :
    ¬ ∃ F : ZFunctor (A := Subgroup.center (DihedralGroup 4)) (SingleObj (Multiplicative ℤ))
        (singleObjCentreAct (Multiplicative ℤ))
        (zpowersHom _ (QuotientGroup.mk (DihedralGroup.sr 0) :
          DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4))),
      F.obj = (fun _ => centerExtension (DihedralGroup 4)) ∧
        ∀ x, F.map (SingleObj.toEnd (Multiplicative ℤ) (Multiplicative.ofAdd 1)) x = x := by
  rintro ⟨⟨obj, map, map_id, map_comp, map_act⟩, hobj, hmap⟩
  subst hobj
  have h := map_act (SingleObj.star _) (Multiplicative.ofAdd 1) (DihedralGroup.sr 0)
    (DihedralGroup.r 1) (by simp [centerExtension]; rfl)
  have h3 : (DihedralGroup.sr 0 * DihedralGroup.r 1 * (DihedralGroup.sr 0)⁻¹ : DihedralGroup 4) =
      DihedralGroup.r 1 := h.symm.trans (hmap _)
  revert h3
  decide

