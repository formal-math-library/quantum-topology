/-
D-triangulations carried along homeomorphisms.
-/
import Canon.QuantumHyperbolic.DTriangulation
import Canon.RelativeModular.Spherical.StateSum.Proofs.Transport.Triangulation

/-!
# D-triangulations carried along a homeomorphism

A homeomorphism `f` from `W` onto `W'` carries a charged D-triangulation of `(W, L, ρ)` to one of
`(W', f '' L, ρ')` with the same combinatorics, branching, cocycle and charge, whenever `ρ'` is
conjugate to `ρ` read through `f⁻¹` and a path from the base point of `W` to the image of the one
of `W'`.

## Main definitions and results

* `SpineCalculus.represents_imageTriangulation`: the holonomy along the homeomorphism.
* `SpineCalculus.imageDTriangulation`: the D-triangulation followed by `f`.
-/

noncomputable section

open TuraevViro QuantumHyperbolic

namespace SpineCalculus

variable {W W' : Type*} [TopologicalSpace W] [TopologicalSpace W'] {x₀ : W} {x₀' : W'}

/-- The loop of `W` at `x₀` that goes along `η`, then along the image under `f⁻¹` of a loop of
`W'`, and back along `η`. -/
def pullbackLoop (f : W ≃ₜ W') (η : Path.Homotopic.Quotient x₀ (f.symm x₀'))
    (ℓ : Path.Homotopic.Quotient x₀' x₀') : Path.Homotopic.Quotient x₀ x₀ :=
  η.trans ((ℓ.map (f.symm : C(W', W))).trans η.symm)

/-- The image of the triangulation under `f` carries the cocycle `z` with the holonomy `ρ'`, if
`ρ'` is conjugate to `ρ` read through `f⁻¹` and the path `η`. -/
theorem represents_imageTriangulation (T : GluedTetrahedra W) (h : ∀ t a, ¬ T.ideal t a)
    (z : T.Tet → Fin 4 → Fin 4 → PSL2) {ρ : FundamentalGroup W x₀ →* PSL2}
    (hz : Represents T h z ρ) (f : W ≃ₜ W') (η : Path.Homotopic.Quotient x₀ (f.symm x₀'))
    {ρ' : FundamentalGroup W' x₀' →* PSL2} (g : PSL2)
    (hρ : ∀ ℓ, ρ' (FundamentalGroup.fromPath ℓ) =
      g * ρ (FundamentalGroup.fromPath (pullbackLoop f η ℓ)) * g⁻¹) :
    Represents (imageTriangulation T f) h z ρ' := by
  obtain ⟨F, hedge, hloop⟩ := hz
  refine ⟨fun p ξ => g * F (f.symm p) (η.trans (ξ.map (f.symm : C(W', W)))),
    fun t a b ξ => ?_, fun p ℓ ξ => ?_⟩
  · have key : ∀ (p q : W) (ζ : Path p q), p = corner T h t a → q = corner T h t b →
        (∀ s, ζ s = edgePath T h t a b s) → ∀ μ : Path.Homotopic.Quotient x₀ p,
          F q (μ.trans (Path.Homotopic.Quotient.mk ζ)) = F p μ * z t a b := by
      rintro p q ζ rfl rfl hζ μ
      obtain rfl : ζ = edgePath T h t a b := Path.ext (funext hζ)
      exact hedge t a b μ
    induction ξ using Path.Homotopic.Quotient.ind with | mk ξ =>
    dsimp only
    refine Eq.trans (congrArg (g * ·) (Eq.trans ?_ (key _ _
      ((edgePath (imageTriangulation T f) h t a b).map (f.symm : C(W', W)).continuous)
      (f.symm_apply_apply _) (f.symm_apply_apply _) (fun s => f.symm_apply_apply _)
      (η.trans ((Path.Homotopic.Quotient.mk ξ).map (f.symm : C(W', W))))))) (mul_assoc _ _ _).symm
    refine congrArg (F _) ?_
    refine Eq.trans (congrArg η.trans ?_) (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
    show Path.Homotopic.Quotient.mk ((ξ.trans _).map _) =
      Path.Homotopic.Quotient.mk ((ξ.map _).trans (Path.map _ _))
    rw [Path.map_trans]
  · dsimp only
    rw [hρ, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc, mul_assoc, inv_mul_cancel_left, ← hloop]
    congr 2
    rw [pullbackLoop, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc η.symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
    congr 1
    induction ℓ using Path.Homotopic.Quotient.ind with | mk ℓ =>
    induction ξ using Path.Homotopic.Quotient.ind with | mk ξ =>
    show Path.Homotopic.Quotient.mk ((ℓ.trans ξ).map _) =
      Path.Homotopic.Quotient.mk ((ℓ.map _).trans (ξ.map _))
    rw [Path.map_trans]

variable {L : Set W} {L' : Set W'} {ρ : FundamentalGroup W x₀ →* PSL2}

/-- The D-triangulation of `(W', L', ρ')` obtained from one of `(W, L, ρ)` by a homeomorphism `f`
with `f '' L = L'`: tetrahedra, link edges, branching, cocycle and charge are the same. -/
def imageDTriangulation (T : DTriangulation W L ρ) (f : W ≃ₜ W') (hL : f '' L = L')
    (η : Path.Homotopic.Quotient x₀ (f.symm x₀')) {ρ' : FundamentalGroup W' x₀' →* PSL2}
    (g : PSL2) (hρ : ∀ ℓ, ρ' (FundamentalGroup.fromPath ℓ) =
      g * ρ (FundamentalGroup.fromPath (pullbackLoop f η ℓ)) * g⁻¹) :
    DTriangulation W' L' ρ' where
  tri := imageTriangulation T.tri f
  not_ideal := T.not_ideal
  corner_ne t a b hab h := T.corner_ne t a b hab (f.injective h)
  H := T.H
  link_eq := by
    refine hL.symm.trans ((congrArg (f '' ·) T.link_eq).trans (Set.ext fun p => ?_))
    constructor
    · rintro ⟨q, ⟨t, a, b, hab, hH, s, rfl⟩, rfl⟩
      exact ⟨t, a, b, hab, hH, s, rfl⟩
    · rintro ⟨t, a, b, hab, hH, s, rfl⟩
      exact ⟨_, ⟨t, a, b, hab, hH, s, rfl⟩, rfl⟩
  corner_mem t a := hL ▸ ⟨_, T.corner_mem t a, rfl⟩
  rank := T.rank
  isBranching := T.isBranching
  z := T.z
  isCocycle := T.isCocycle
  represents := represents_imageTriangulation T.tri T.not_ideal T.z T.represents f η g hρ
  ne_infty := T.ne_infty
  full := T.full
  charge := T.charge
  isIntegralCharge := T.isIntegralCharge

end SpineCalculus

end
