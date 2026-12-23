import Canon.Published.QuantumGroup.UniversalProperty
import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.RootLattice
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the universal property of a quantum group

The generators correspond to the identity homomorphism. Elements which satisfy the defining
relations are the images of the generators under exactly one algebra homomorphism. The
correspondence is natural in the algebra. The sign character of `U_q(𝔰𝔩₂)` is obtained from the
values `0`, `0` and `-1` at the generators `E`, `F` and `K`.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup

namespace UniversalPropertySanity

variable {k : Type*} [Field k] {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {B : Type*} [Ring B] [Algebra k B]

/-- The generators of `U_q(𝔤)` correspond to the identity homomorphism. -/
theorem homEquiv_id (q : kˣ) (R : LatticeDatum C Λ) :
    (homEquiv q R (AlgHom.id k (Uq k q R))).1 = (Uq.E k q R, Uq.F k q R, Uq.K k q R) :=
  rfl

/-- The correspondence is natural: the composite with a homomorphism `ψ` corresponds to the images
under `ψ`. -/
theorem homEquiv_comp {B' : Type*} [Ring B'] [Algebra k B'] (q : kˣ) (R : LatticeDatum C Λ)
    (φ : Uq k q R →ₐ[k] B) (ψ : B →ₐ[k] B') :
    (homEquiv q R (ψ.comp φ)).1 = (fun i => ψ ((homEquiv q R φ).1.1 i),
      fun i => ψ ((homEquiv q R φ).1.2.1 i), fun μ => ψ ((homEquiv q R φ).1.2.2 μ)) :=
  rfl

/-- The homomorphism of elements which satisfy the defining relations sends the generators to
them. -/
theorem homEquiv_symm_apply (q : kˣ) (R : LatticeDatum C Λ) (e f : I → B) (t : Λ → B)
    (h : SatisfiesRelations q R e f t) :
    (∀ i, (homEquiv q R).symm ⟨(e, f, t), h⟩ (Uq.E k q R i) = e i) ∧
      (∀ i, (homEquiv q R).symm ⟨(e, f, t), h⟩ (Uq.F k q R i) = f i) ∧
      ∀ μ, (homEquiv q R).symm ⟨(e, f, t), h⟩ (Uq.K k q R μ) = t μ := by
  have h1 := congrArg Subtype.val ((homEquiv q R).apply_symm_apply ⟨(e, f, t), h⟩)
  exact ⟨fun i => congrFun (congrArg Prod.fst h1) i,
    fun i => congrFun (congrArg (fun x => x.2.1) h1) i,
    fun μ => congrFun (congrArg (fun x => x.2.2) h1) μ⟩

/-- Elements which satisfy the defining relations are the images of the generators under exactly
one algebra homomorphism. -/
theorem existsUnique_algHom (q : kˣ) (R : LatticeDatum C Λ) {e f : I → B} {t : Λ → B}
    (h : SatisfiesRelations q R e f t) :
    ∃! φ : Uq k q R →ₐ[k] B, (∀ i, φ (Uq.E k q R i) = e i) ∧ (∀ i, φ (Uq.F k q R i) = f i) ∧
      ∀ μ, φ (Uq.K k q R μ) = t μ := by
  refine ⟨_, homEquiv_symm_apply q R e f t h, fun ψ hψ => ?_⟩
  rw [Equiv.eq_symm_apply]
  exact Subtype.ext (Prod.ext (funext hψ.1) (Prod.ext (funext hψ.2.1) (funext hψ.2.2)))

/-- The sign character of `U_q(𝔰𝔩₂)`: it corresponds to the elements `0`, `0` and `(-1) ^ n` in the
places of `E`, `F` and `K (n α)`. -/
theorem exists_homEquiv_eq_sign (q : kˣ) :
    ∃ φ : Uq k q (RootDatum.rootLattice CartanDatum.slTwo) →ₐ[k] k,
      (homEquiv q _ φ).1 = (fun _ => 0, fun _ => 0, fun μ => (((-1) ^ μ 0 : kˣ) : k)) := by
  have h : SatisfiesRelations q (RootDatum.rootLattice CartanDatum.slTwo) (fun _ => (0 : k))
      (fun _ => 0) (fun μ => (((-1) ^ μ 0 : kˣ) : k)) :=
    { torus_zero := by simp
      torus_add := fun μ ν => by simp [zpow_add₀]
      torus_mul_e := fun _ _ => by simp
      torus_mul_f := fun _ _ => by simp
      commutator := fun i => by simp [← inv_zpow]
      commute := fun _ _ _ => rfl
      serre_e := fun _ _ _ => by simp [qSerre]
      serre_f := fun _ _ _ => by simp [qSerre] }
  exact ⟨(homEquiv q _).symm ⟨_, h⟩, congrArg Subtype.val ((homEquiv q _).apply_symm_apply _)⟩

end UniversalPropertySanity

end Published.QuantumGroup
