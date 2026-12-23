import Canon.RepresentationTheory.Soergel.Classical.Basic
import Mathlib.RepresentationTheory.Rep.Basic

open CategoryTheory

namespace RT.Witnesses.RepresentationTheory.Soergel.Classical.Basic

/-- The two one-dimensional `ℚ`-representations of `ℤˣ`: `true ↦` trivial, `false ↦` sign. -/
noncomputable def trivSignRep : Bool → Representation ℚ ℤˣ ℚ
  | true => Representation.trivial ℚ ℤˣ ℚ
  | false => Representation.ofDistribMulAction ℚ ℤˣ ℚ

/-- The trivial and sign representations of `ℤˣ` as objects of `Rep ℚ ℤˣ`. -/
noncomputable abbrev trivSign (x : Bool) : Rep ℚ ℤˣ := Rep.of (trivSignRep x)

theorem trivSign_ρ_neg_one (x : Bool) (v : ℚ) :
    (trivSign x).ρ (-1) v = if x then v else -v := by
  cases x
  · change (-1 : ℤˣ) • v = -v
    rw [Units.neg_smul, one_smul]
  · rfl

/-- A morphism `B_x ⟶ B_y` is determined by the image of `1 : ℚ`. -/
theorem hom_apply_eq (x y : Bool) (f : trivSign x ⟶ trivSign y) (v : ℚ) :
    f.hom.toLinearMap v = v * f.hom (1 : ℚ) := by
  calc f.hom.toLinearMap v = f.hom.toLinearMap (v • (1 : ℚ)) := by rw [smul_eq_mul, mul_one]
    _ = v • f.hom.toLinearMap (1 : ℚ) := LinearMap.map_smul _ _ _
    _ = v * f.hom (1 : ℚ) := rfl

/-- The trivial and sign representations of `ℤˣ` over `ℚ` are Hom-orthonormal:
`Hom(B_x, B_y) = δ_{xy} ℚ`. Catalogue: rt-con-coefficient-vector-spaces-e-z-m-objects-c-c. -/
instance isHomOrthonormal_trivSign : Soergel.IsHomOrthonormal trivSign ℚ where
  bijective_smul_id x := by
    refine ⟨fun c d hcd => ?_, fun f => ⟨f.hom (1 : ℚ), ?_⟩⟩
    · have := congrArg (fun f : trivSign x ⟶ trivSign x => f.hom (1 : ℚ)) hcd
      simpa [Rep.smul_hom] using this
    · refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
      rw [hom_apply_eq x x f v, mul_comm]
      rfl
  subsingleton_hom x y hxy := by
    refine ⟨fun f g => ?_⟩
    suffices h : ∀ f : trivSign x ⟶ trivSign y, f = 0 by rw [h f, h g]
    intro f
    have h1 := Rep.hom_comm_apply f (-1) (1 : ℚ)
    rw [trivSign_ρ_neg_one, trivSign_ρ_neg_one] at h1
    have h0 : f.hom (1 : ℚ) = 0 := by
      cases x <;> cases y <;> simp at hxy <;> simp at h1 <;> linarith
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
    rw [hom_apply_eq x y f v, h0, mul_zero]
    rfl

end RT.Witnesses.RepresentationTheory.Soergel.Classical.Basic
