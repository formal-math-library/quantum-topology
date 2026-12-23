import Canon.RepresentationTheory.FiniteGroup.TwistedFDRep
import Canon.Lemmas.RepresentationTheory.ProjRepAbelian
import Canon.Lemmas.RepresentationTheory.PauliOperators
import Canon.RingTheory.TwistedGroupAlgebra.Sanity
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.RepresentationTheory.Basic

/-!
# Tests for projective representations with a given Schur multiplier
-/

namespace TwistedFDRepSanity

universe w u₁ u

open CategoryTheory RepresentationTheory TwistedGroupAlgebra

variable {k : Type w} [Field k] {L : Type u₁} [Group L] {ψ : L → L → kˣ}

/-- The operator of the identity of the group is the scalar `ψ 1 1`: the cocycle is not assumed
normalised, and this value fixes `ψ` against its inverse. -/
theorem rho_one (X : TwistedFDRep.Obj.{w, u₁, u} k L ψ) :
    (X.ρ 1 : Module.End k X.V) = (ψ 1 1 : k) • (1 : Module.End k X.V) := by
  have h := X.map_mul 1 1
  rw [mul_one, ← Module.End.mul_eq_comp, ← smul_one_mul] at h
  exact (X.ρ 1).isUnit.mul_left_injective h

/-- The scalars `χ g` of a function `χ : L → kˣ` act on `k` as a `ψ`-projective representation
exactly when `ψ` is the coboundary of `χ`; so `ψ` is read off from the operators. -/
theorem exists_scalar_iff (χ : L → kˣ) :
    (∃ X : TwistedFDRep.Obj.{w, u₁, w} k L ψ, ∃ e : X.V ≃ₗ[k] k,
        ∀ g v, e ((X.ρ g : Module.End k X.V) v) = (χ g : k) * e v) ↔
      ∀ g h, χ g * χ h = ψ g h * χ (g * h) := by
  constructor
  · rintro ⟨X, e, he⟩ g h
    have h1 := LinearMap.congr_fun (X.map_mul g h) (e.symm 1)
    have h2 := congrArg e h1
    rw [LinearMap.comp_apply, he, he, LinearMap.smul_apply, map_smul, he, e.apply_symm_apply,
      smul_eq_mul, mul_one, mul_one] at h2
    exact Units.ext (by simpa using h2)
  · intro hχ
    refine ⟨TwistedFDRep.Obj.mk k
      (fun g => Units.map (algebraMap k (Module.End k k) : k →* Module.End k k) (χ g))
      (fun g h => ?_), LinearEquiv.refl k k, fun g v => ?_⟩
    · ext
      have h1 := congrArg (fun c : kˣ => (c : k)) (hχ g h)
      simpa [mul_comm] using h1
    · rfl

/-- For the trivial group and the constant `ψ = 2` over `ℚ`, the scalar `2` on `ℚ` is an object:
`2 * 2 = 2 * 2`. The scalar `1 / 2`, which would be an object for the inverse of `ψ`, is not. -/
theorem exists_scalar_two :
    (∃ X : TwistedFDRep.Obj.{0, 0, 0} ℚ Unit (fun _ _ => Units.mk0 2 two_ne_zero),
      ∃ e : X.V ≃ₗ[ℚ] ℚ, ∀ g v, e ((X.ρ g : Module.End ℚ X.V) v) = 2 * e v) ∧
    ¬ ∃ X : TwistedFDRep.Obj.{0, 0, 0} ℚ Unit (fun _ _ => Units.mk0 2 two_ne_zero),
      ∃ e : X.V ≃ₗ[ℚ] ℚ, ∀ g v, e ((X.ρ g : Module.End ℚ X.V) v) = 2⁻¹ * e v := by
  constructor
  · exact (exists_scalar_iff (ψ := fun _ _ => Units.mk0 (2 : ℚ) two_ne_zero)
      (fun _ : Unit => Units.mk0 (2 : ℚ) two_ne_zero)).2 fun _ _ => rfl
  · intro h
    have h1 := (exists_scalar_iff (ψ := fun _ _ => Units.mk0 (2 : ℚ) two_ne_zero)
      (fun _ : Unit => Units.mk0 (2⁻¹ : ℚ) (inv_ne_zero two_ne_zero))).1 h () ()
    have h2 := congrArg (fun c : ℚˣ => (c : ℚ)) h1
    norm_num at h2

/-- For `ψ = 1` the operators of an object are a representation of the group. -/
theorem exists_representation (X : TwistedFDRep.Obj.{w, u₁, u} k L (fun _ _ => 1)) :
    ∃ r : Representation k L X.V, ∀ g, r g = (X.ρ g : Module.End k X.V) := by
  refine ⟨{ toFun := fun g => (X.ρ g : Module.End k X.V)
            map_one' := ?_
            map_mul' := fun g h => ?_ }, fun _ => rfl⟩
  · exact (rho_one X).trans (one_smul _ _)
  · exact ((X.map_mul g h).trans (one_smul _ _)).symm

/-- For `ψ = 1` every representation of the group on a finite-dimensional space is an object. -/
theorem exists_of_representation {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (r : Representation k L V) :
    ∃ X : TwistedFDRep.Obj.{w, u₁, u} k L (fun _ _ => 1), ∃ e : X.V ≃ₗ[k] V,
      ∀ g v, e ((X.ρ g : Module.End k X.V) v) = r g (e v) := by
  refine ⟨TwistedFDRep.Obj.mk V (fun g => ⟨r g, r g⁻¹, ?_, ?_⟩) (fun g h => ?_),
    LinearEquiv.refl k V, fun _ _ => rfl⟩
  · rw [← map_mul, mul_inv_cancel, map_one]
  · rw [← map_mul, inv_mul_cancel, map_one]
  · rw [Units.val_one, one_smul]
    exact (map_mul r g h).symm

/-- The objects are modules of the twisted group algebra: the operators of an object are the
action of the generators `e_g` for exactly one algebra homomorphism from the twisted group
algebra to the endomorphisms of the space. -/
theorem existsUnique_algHom (X : TwistedFDRep.Obj.{w, u₁, u} k L ψ) :
    ∃! φ : TwistedGroupAlgebra k ψ →ₐ[k] Module.End k X.V,
      ∀ g, φ (of ψ g) = (X.ρ g : Module.End k X.V) :=
  TwistedGroupAlgebraSanity.existsUnique_algHom_end ψ (fun g => (X.ρ g : Module.End k X.V))
    (fun g => (X.ρ g).isUnit) X.map_mul

/-- Conversely, every finite-dimensional module of the twisted group algebra is an object, with
the generators `e_g` as its operators. -/
theorem exists_of_algHom {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (φ : TwistedGroupAlgebra k ψ →ₐ[k] Module.End k V) :
    ∃ X : TwistedFDRep.Obj.{w, u₁, u} k L ψ, ∃ e : X.V ≃ₗ[k] V,
      ∀ g v, e ((X.ρ g : Module.End k X.V) v) = φ (of ψ g) (e v) := by
  obtain ⟨hu, hm⟩ := TwistedGroupAlgebraSanity.isUnit_algHom_of_and_mul ψ φ
  exact ⟨TwistedFDRep.Obj.mk V (fun g => (hu g).unit) (fun g h => hm g h),
    LinearEquiv.refl k V, fun _ _ => rfl⟩

/-- The morphisms are the homomorphisms of modules of the twisted group algebra: a linear map
underlies a morphism exactly when it commutes with the action of every element of the
algebra. -/
theorem exists_hom_iff (X Y : TwistedFDRep.Obj.{w, u₁, u} k L ψ)
    (φ : TwistedGroupAlgebra k ψ →ₐ[k] Module.End k X.V)
    (hφ : ∀ g, φ (of ψ g) = (X.ρ g : Module.End k X.V))
    (φ' : TwistedGroupAlgebra k ψ →ₐ[k] Module.End k Y.V)
    (hφ' : ∀ g, φ' (of ψ g) = (Y.ρ g : Module.End k Y.V)) (f : X.V →ₗ[k] Y.V) :
    (∃ F : X ⟶ Y, TwistedFDRep.toLinearMap F = f) ↔ ∀ a, f ∘ₗ φ a = φ' a ∘ₗ f := by
  constructor
  · rintro ⟨F, rfl⟩ a
    have ha : a ∈ Submodule.span k (Set.range (of ψ)) := by
      rw [TwistedGroupAlgebraSanity.span_range_of]
      trivial
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      rw [hφ, hφ']
      exact TwistedFDRep.toLinearMap_comp_ρ F g
    | zero => rw [map_zero, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | add x y _ _ hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
    | smul c x _ hx => rw [map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp, hx]
  · intro h
    exact ⟨⟨f, fun g => by rw [← hφ, ← hφ']; exact h _⟩, rfl⟩

/-- If `ψ` is not a 2-cocycle, only the zero space carries operators with the rule of `ψ`. -/
theorem subsingleton_of_not_cocycle (X : TwistedFDRep.Obj.{w, u₁, u} k L ψ)
    (hψ : ¬ ∀ f g h, ψ f g * ψ (f * g) h = ψ g h * ψ f (g * h)) : Subsingleton X.V := by
  obtain ⟨φ, -, -⟩ := existsUnique_algHom X
  have hT : Subsingleton (TwistedGroupAlgebra k ψ) :=
    not_nontrivial_iff_subsingleton.1 fun hN =>
      hψ ((TwistedGroupAlgebraSanity.nontrivial_iff ψ).1 hN)
  have h1 : (1 : Module.End k X.V) = 0 := by
    rw [← map_one φ, Subsingleton.elim (1 : TwistedGroupAlgebra k ψ) 0, map_zero]
  refine ⟨fun v w => ?_⟩
  have hv := LinearMap.congr_fun h1 v
  have hw := LinearMap.congr_fun h1 w
  rw [Module.End.one_apply, LinearMap.zero_apply] at hv hw
  rw [hv, hw]

/-- Something that is not an object: over `ℚ`, for the group with two elements and the function
`ψ` with `ψ 1 s = 2` and the value `1` elsewhere, which is not a 2-cocycle, no space other than
zero has such operators. -/
theorem subsingleton_of_two
    (X : TwistedFDRep.Obj.{0, 0, 0} ℚ (Multiplicative (ZMod 2))
      (fun a b => if a = 1 ∧ b ≠ 1 then Units.mk0 2 two_ne_zero else 1)) :
    Subsingleton X.V := by
  refine subsingleton_of_not_cocycle X fun h => ?_
  have h1 := h 1 1 (Multiplicative.ofAdd 1)
  have h2 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  simp only [mul_one, one_mul, true_and, ne_eq, not_true_eq_false, if_false, h2,
    not_false_eq_true, if_true] at h1
  have h3 := congrArg (fun c : ℚˣ => (c : ℚ)) h1
  norm_num at h3

/-- The example of the sources: the Pauli matrices `X ^ a₁ * Z ^ a₂` are a projective
representation of the four-group on `ℂ²` for the sign `(-1) ^ (a₂ * b₁)`. -/
theorem exists_pauli :
    ∃ X : TwistedFDRep.Obj.{0, 0, 0} ℂ (Multiplicative (ZMod 2 × ZMod 2)) PauliRep.cocycle,
      ∃ e : X.V ≃ₗ[ℂ] (Fin 2 → ℂ),
        ∀ a v, e ((X.ρ a : Module.End ℂ X.V) v) = (PauliRep.matrix a).mulVec (e v) :=
  ⟨TwistedFDRep.Obj.mk (Fin 2 → ℂ) PauliRep.op PauliRep.op_comp, LinearEquiv.refl ℂ _,
    fun _ _ => rfl⟩

/-- The only endomorphisms of the representation by the Pauli matrices are the scalars: the
morphisms have to commute with every operator, and this object is simple. -/
theorem pauli_end_eq_smul_id
    (X : TwistedFDRep.Obj.{0, 0, 0} ℂ (Multiplicative (ZMod 2 × ZMod 2)) PauliRep.cocycle)
    (e : X.V ≃ₗ[ℂ] (Fin 2 → ℂ))
    (he : ∀ a v, e ((X.ρ a : Module.End ℂ X.V) v) = (PauliRep.matrix a).mulVec (e v))
    (f : X ⟶ X) : ∃ c : ℂ, TwistedFDRep.toLinearMap f = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := PauliRep.eq_smul_id_of_comm
    (e.toLinearMap ∘ₗ TwistedFDRep.toLinearMap f ∘ₗ e.symm.toLinearMap) (fun a => by
      refine LinearMap.ext fun w => ?_
      obtain ⟨u, rfl⟩ := e.surjective w
      have h1 : ∀ u : X.V, (PauliRep.op a : Module.End ℂ (Fin 2 → ℂ)) (e u) =
          e ((X.ρ a : Module.End ℂ X.V) u) := fun u => (he a u).symm
      have h2 := LinearMap.congr_fun (TwistedFDRep.toLinearMap_comp_ρ f a) u
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h2 ⊢
      rw [h1, e.symm_apply_apply, e.symm_apply_apply, h1, h2])
  refine ⟨c, LinearMap.ext fun v => e.injective ?_⟩
  have h3 := LinearMap.congr_fun hc (e v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply,
    LinearMap.smul_apply, LinearMap.id_apply] at h3
  rw [h3, LinearMap.smul_apply, LinearMap.id_apply, map_smul]

/-- A morphism between two objects on which one element of the group acts by different scalars
is zero. -/
theorem hom_eq_zero_of_ne (X Y : TwistedFDRep.Obj.{w, u₁, u} k L ψ) (g : L) (a b : k)
    (hX : (X.ρ g : Module.End k X.V) = a • (1 : Module.End k X.V))
    (hY : (Y.ρ g : Module.End k Y.V) = b • (1 : Module.End k Y.V)) (hab : a ≠ b) (f : X ⟶ Y) :
    TwistedFDRep.toLinearMap f = 0 := by
  refine LinearMap.ext fun v => ?_
  have h1 := LinearMap.congr_fun (TwistedFDRep.toLinearMap_comp_ρ f g) v
  rw [hX, hY, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, Module.End.one_apply, Module.End.one_apply, map_smul] at h1
  have h2 : (a - b) • TwistedFDRep.toLinearMap f v = 0 := by rw [sub_smul, h1, sub_self]
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hab)

/-- Two objects are isomorphic exactly when a linear equivalence of their spaces carries the
operators of the one to the operators of the other. -/
theorem nonempty_iso_iff (X Y : TwistedFDRep.Obj.{w, u₁, u} k L ψ) :
    Nonempty (X ≅ Y) ↔ ∃ e : X.V ≃ₗ[k] Y.V, ∀ g v,
      e ((X.ρ g : Module.End k X.V) v) = (Y.ρ g : Module.End k Y.V) (e v) := by
  constructor
  · rintro ⟨i⟩
    exact ⟨LinearEquiv.ofLinearMap (TwistedFDRep.toLinearMap i.hom) (TwistedFDRep.toLinearMap i.inv)
      (congrArg TwistedFDRep.toLinearMap i.inv_hom_id)
      (congrArg TwistedFDRep.toLinearMap i.hom_inv_id),
      fun g v => LinearMap.congr_fun (TwistedFDRep.toLinearMap_comp_ρ i.hom g) v⟩
  · rintro ⟨e, he⟩
    refine ⟨⟨⟨e.toLinearMap, fun g => LinearMap.ext fun v => he g v⟩,
      ⟨e.symm.toLinearMap, fun g => LinearMap.ext fun v => e.injective ?_⟩,
      Subtype.ext (LinearMap.ext fun v => e.symm_apply_apply v),
      Subtype.ext (LinearMap.ext fun v => e.apply_symm_apply v)⟩⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [he, e.apply_symm_apply, e.apply_symm_apply]

/-- The trivial and the sign character of the group with two elements are objects on `ℚ` for
`ψ = 1`, and they are not isomorphic. -/
theorem exists_not_nonempty_iso :
    ∃ X Y : TwistedFDRep.Obj.{0, 0, 0} ℚ (Multiplicative (ZMod 2)) (fun _ _ => 1),
      Nonempty (X.V ≃ₗ[ℚ] ℚ) ∧ Nonempty (Y.V ≃ₗ[ℚ] ℚ) ∧ ¬ Nonempty (X ≅ Y) := by
  have hsign : ∀ a b : Multiplicative (ZMod 2),
      (if a = 1 then (1 : ℚˣ) else -1) * (if b = 1 then 1 else -1) =
        1 * (if a * b = 1 then 1 else -1) := by
    intro a b
    have h := (by decide : ∀ a b : Multiplicative (ZMod 2), a * b = 1 ↔ (a = 1 ↔ b = 1)) a b
    by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [ha, hb, h]
  obtain ⟨X, eX, hX⟩ := (exists_scalar_iff (k := ℚ) (L := Multiplicative (ZMod 2))
    (ψ := fun _ _ => 1) (fun _ => 1)).2 (fun _ _ => rfl)
  obtain ⟨Y, eY, hY⟩ := (exists_scalar_iff (k := ℚ) (L := Multiplicative (ZMod 2))
    (ψ := fun _ _ => 1) (fun a => if a = 1 then 1 else -1)).2 hsign
  refine ⟨X, Y, ⟨eX⟩, ⟨eY⟩, ?_⟩
  rintro ⟨i⟩
  have h0 : TwistedFDRep.toLinearMap i.hom = 0 := by
    refine hom_eq_zero_of_ne X Y (Multiplicative.ofAdd 1) 1 (-1) ?_ ?_ (by norm_num) i.hom
    · refine LinearMap.ext fun v => eX.injective ?_
      rw [hX]
      simp
    · refine LinearMap.ext fun v => eY.injective ?_
      rw [hY]
      have h2 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
      simp [h2]
  have h1 := LinearMap.congr_fun (congrArg TwistedFDRep.toLinearMap i.hom_inv_id) (eX.symm 1)
  rw [TwistedFDRep.toLinearMap_comp, h0, LinearMap.comp_zero, TwistedFDRep.toLinearMap_id,
    LinearMap.zero_apply, LinearMap.id_apply] at h1
  have h2 := congrArg eX h1
  rw [map_zero, eX.apply_symm_apply] at h2
  exact zero_ne_one h2

/-- For the trivial group and `ψ = 1` the objects are the finite-dimensional vector spaces: each
is `ℚⁿ` for some `n`. -/
theorem exists_linearEquiv_fin (X : TwistedFDRep.Obj.{0, 0, 0} ℚ Unit (fun _ _ => 1)) :
    ∃ n : ℕ, Nonempty (X.V ≃ₗ[ℚ] (Fin n → ℚ)) :=
  ⟨_, ⟨(Module.finBasis ℚ X.V).equivFun⟩⟩

/-- The category is the category `ProjRep` of the module categories of the library, which takes
`ψ` on pairs: the two are equivalent by a functor that keeps the underlying spaces. -/
theorem exists_equivalence_projRep :
    ∃ E : TwistedFDRep.Obj.{w, u₁, u} k L ψ ≌ ProjRep.{w, u₁, u} k L (fun p => ψ p.1 p.2),
      ∀ X, (E.functor.obj X).V = X.V := by
  let F : TwistedFDRep.Obj.{w, u₁, u} k L ψ ⥤ ProjRep.{w, u₁, u} k L (fun p => ψ p.1 p.2) :=
    { obj := fun X =>
        { V := X.V
          ρ := { toFun := X.ρ
                 map_mul := fun g h => X.map_mul g h } }
      map := fun f => ⟨TwistedFDRep.toLinearMap f,
        fun g v => LinearMap.congr_fun (TwistedFDRep.toLinearMap_comp_ρ f g) v⟩ }
  let G : ProjRep.{w, u₁, u} k L (fun p => ψ p.1 p.2) ⥤ TwistedFDRep.Obj.{w, u₁, u} k L ψ :=
    { obj := fun X => TwistedFDRep.Obj.mk X.V X.ρ.toFun (fun g h => X.ρ.map_mul g h)
      map := fun f => ⟨f.1, fun g => LinearMap.ext fun v => f.2 g v⟩ }
  let η : ∀ X : TwistedFDRep.Obj.{w, u₁, u} k L ψ, X ≅ G.obj (F.obj X) := fun X =>
    ⟨⟨LinearMap.id, fun _ => rfl⟩, ⟨LinearMap.id, fun _ => rfl⟩, Subtype.ext rfl, Subtype.ext rfl⟩
  let ε : ∀ X : ProjRep.{w, u₁, u} k L (fun p => ψ p.1 p.2), F.obj (G.obj X) ≅ X := fun X =>
    ⟨⟨LinearMap.id, fun _ _ => rfl⟩, ⟨LinearMap.id, fun _ _ => rfl⟩, ProjRep.Hom.ext rfl,
      ProjRep.Hom.ext rfl⟩
  exact ⟨{ functor := F
           inverse := G
           unitIso := NatIso.ofComponents η (fun _ => Subtype.ext rfl)
           counitIso := NatIso.ofComponents ε (fun _ => ProjRep.Hom.ext rfl)
           functor_unitIso_comp := fun _ => ProjRep.Hom.ext rfl }, fun _ => rfl⟩

/-- The category is abelian, with the addition of linear maps on its morphisms. -/
theorem exists_abelian :
    ∃ A : Abelian (TwistedFDRep.Obj.{w, u₁, u} k L ψ),
      A.toPreadditive = (inferInstance : Preadditive (TwistedFDRep.Obj.{w, u₁, u} k L ψ)) := by
  obtain ⟨E, -⟩ := exists_equivalence_projRep (k := k) (L := L) (ψ := ψ)
  have : Limits.HasFiniteProducts (TwistedFDRep.Obj.{w, u₁, u} k L ψ) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence E.functor⟩
  exact ⟨abelianOfEquivalence E.functor, rfl⟩

end TwistedFDRepSanity
