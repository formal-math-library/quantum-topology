import Canon.AlgebraicGeometry.AffineGrassmannian.LoopRotation
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RingTheory.PicardGroup

noncomputable section

open HopfAlgebra

namespace AlgebraicGeometry

namespace LoopGroup

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  (R : Type*) [CommRing R] [Algebra k R]

/-- The rotation torus `𝔾_m^rot(R) = Rˣ` acting on the loop group `LG(R) = G(R((t)))` by group
automorphisms, `(a · γ)(t) = γ(at)`: the composite of `rotation : Rˣ →* Aut⁺(D)(R)` with the action
`σ ↦ (γ ↦ σ ∘ γ)` of `Aut(D)(R)` on `G(R((t)))`.
See more: zhu-intro-affine-grassmannians, §2.5, prose (p. 36).
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
def rotationAut : Rˣ →* MulAut (LoopGroup k H R) :=
  have e : ∀ (σ τ : discAut R) γ,
      AffineGrassmannian.discAutLoop R k H (σ * τ) γ =
        AffineGrassmannian.discAutLoop R k H σ (AffineGrassmannian.discAutLoop R k H τ γ) :=
    fun _ _ _ => Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))
  have e1 : ∀ γ, AffineGrassmannian.discAutLoop R k H 1 γ = γ :=
    fun _ => Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))
  let ρ : Rˣ →* discAut R := (Subgroup.inclusion inf_le_left).comp (rotation R)
  { toFun := fun a =>
      { toFun := AffineGrassmannian.discAutLoop R k H (ρ a)
        invFun := AffineGrassmannian.discAutLoop R k H (ρ a⁻¹)
        left_inv := fun γ => by rw [← e, ← map_mul, inv_mul_cancel, map_one, e1]
        right_inv := fun γ => by rw [← e, ← map_mul, mul_inv_cancel, map_one, e1]
        map_mul' := map_mul _ }
    map_one' := MulEquiv.ext fun γ => by
      change AffineGrassmannian.discAutLoop R k H (ρ 1) γ = γ
      rw [map_one, e1]
    map_mul' := fun a b => MulEquiv.ext fun γ => by
      change AffineGrassmannian.discAutLoop R k H (ρ (a * b)) γ =
        AffineGrassmannian.discAutLoop R k H (ρ a) (AffineGrassmannian.discAutLoop R k H (ρ b) γ)
      rw [map_mul, e] }

/-- A central extension `1 → 𝔾_m → LĜ → LG → 1` of the loop group at a test ring `R`, with
`LĜ(R) = E`, together with a lift of the rotation action of `𝔾_m^rot` to `LĜ` fixing the central
`𝔾_m`: the data from which `LG̃ = LĜ ⋊ 𝔾_m^rot` is formed. The extension class (the level) is not
fixed: the source's `LĜ` (from the determinant line bundle on `Gr_G`) is one instance.
See more: zhu-intro-affine-grassmannians, §2.5, prose (p. 36).
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
structure RotationCentralExtension (E : Type*) [Group E] where
  /-- The central subgroup `𝔾_m(R) = Rˣ → LĜ(R)`. -/
  central : Rˣ →* E
  /-- The projection `LĜ(R) → LG(R)`. -/
  proj : E →* LoopGroup k H R
  /-- `𝔾_m → LĜ` is injective. -/
  central_injective : Function.Injective central
  /-- Exactness in the middle: the kernel of `LĜ → LG` is `𝔾_m`. -/
  ker_proj : proj.ker = central.range
  /-- The extension is central. -/
  range_central_le_center : central.range ≤ Subgroup.center E
  /-- The class in `Pic R` of the fibre of `LĜ → LG` over `γ`, a `𝔾_m`-torsor over `Spec R`: the
  obstruction to lifting `γ` to `LĜ(R)`, a homomorphism because the extension is central. -/
  fibreClass : LoopGroup k H R →* CommRing.Pic R
  /-- `LĜ → LG` is surjective Zariski locally: `γ` lifts to `LĜ(R)` exactly when its fibre is a
  trivial line bundle (so `proj` is surjective when `Pic R` is trivial). -/
  range_proj : proj.range = fibreClass.ker
  /-- The lifted rotation action of `𝔾_m^rot(R) = Rˣ` on `LĜ(R)`. -/
  rotation : Rˣ →* MulAut E
  /-- The lifted rotation fixes the central `𝔾_m`. -/
  rotation_central (a z : Rˣ) : rotation a (central z) = central z
  /-- The lifted rotation covers the rotation `γ(t) ↦ γ(at)` of `LG`. -/
  proj_rotation (a : Rˣ) (e : E) : proj (rotation a e) = rotationAut k H R a (proj e)

end LoopGroup

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {R : Type*} [CommRing R] [Algebra k R] {E : Type*} [Group E]

/-- The extended loop group `LG̃(R) = LĜ(R) ⋊ 𝔾_m^rot(R)` of a central extension `LĜ` of the loop
group with lifted rotation: the semidirect product in which `a ∈ Rˣ` acts on `LĜ(R)` by the lifted
rotation, so `a e a⁻¹ = a · e` (Mathlib's `SemidirectProduct.inl_aut`).
See more: zhu-intro-affine-grassmannians, §2.5, prose (p. 36).
Catalogue: rt-con-extended-loop-group-lg-l-g-m-rot. -/
abbrev ExtendedLoopGroup (ext : LoopGroup.RotationCentralExtension k H R E) := E ⋊[ext.rotation] Rˣ

end AlgebraicGeometry
