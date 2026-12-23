import Canon.CategoryTheory.Monoidal.Action.VecG
import Canon.CategoryTheory.Monoidal.Action.VecG.Sanity
import Mathlib.Algebra.Group.TypeTags.Finite

namespace RT.Witnesses.CategoryTheory.Monoidal.Action.VecG

open _root_.CategoryTheory

/-- The Klein four-group `ℤ/2 × ℤ/2`, written multiplicatively. -/
abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)

/-- The sign `(-1)^x` of `x : ℤ/2`, as a unit of `ℚ`. -/
def sgn (x : ZMod 2) : ℚˣ := if x = 1 then -1 else 1

/-- The sign is additive: `(-1)^{x + y} = (-1)^x (-1)^y`. -/
theorem sgn_add (x y : ZMod 2) : sgn (x + y) = sgn x * sgn y := by
  fin_cases x <;> fin_cases y <;> simp [sgn] <;> rfl

/-- The Heisenberg 2-cocycle `ξ(a, b) = (-1)^{a₂ b₁}` on the Klein four-group. -/
def heisenberg (p : Klein × Klein) : ℚˣ :=
  sgn ((Multiplicative.toAdd p.1).2 * (Multiplicative.toAdd p.2).1)

/-- The Heisenberg function satisfies the 2-cocycle identity. -/
theorem heisenberg_cocycle (a b c : Klein) :
    heisenberg (a, b) * heisenberg (a * b, c) = heisenberg (b, c) * heisenberg (a, b * c) := by
  simp only [heisenberg, ← sgn_add, toAdd_mul, Prod.fst_add, Prod.snd_add]
  congr 1
  ring

/-- The Heisenberg cocycle is nontrivial on a pair: `ξ(e₂, e₁) = -1`. -/
theorem heisenberg_ne_one :
    heisenberg (Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 0)) ≠ 1 := by
  simp [heisenberg, sgn]

/-- The twisted group algebra `ℚ_ξ[K]` of the Klein four-group with the Heisenberg cocycle: basis
`e_c` (`c : K`) with `e_c` in degree `c` (`φ = id`), and `act b` the right multiplication by `e_b`,
`e_c e_b = ξ(c, b) e_{cb}`. It is the simple object `δ_K` of the `Vec_K`-module category
`M(K, ξ)` (the source's `k_ψ[H]` at `H = K`). -/
def heisenbergAlgebra :
    EquivariantGradedSpace.{0} ℚ (MonoidHom.id Klein) heisenberg :=
  EquivariantGradedSpace.twistedRegular (MonoidHom.id Klein) heisenberg heisenberg_cocycle

/-- `ℚ_ξ[K]` is nonzero: every homogeneous component `ℚ e_c` is nonzero. -/
theorem heisenbergAlgebra_grading_ne_bot (c : Klein) : heisenbergAlgebra.grading c ≠ ⊥ := by
  change EquivariantGradedSpace.fibre (MonoidHom.id Klein) c ≠ ⊥
  rw [EquivariantGradedSpace.fibre_ne_bot_iff]
  exact ⟨c, rfl⟩

/-- The identity morphism `𝟙 : ℚ_ξ[K] → ℚ_ξ[K]` of the category `N`, as a term of `Hom`. -/
def heisenbergAlgebraId : EquivariantGradedSpace.Hom heisenbergAlgebra heisenbergAlgebra :=
  ⟨LinearMap.id, fun _ _ h => h, fun _ _ => rfl⟩

/-- The identity morphism of `ℚ_ξ[K]` is nonzero. -/
theorem heisenbergAlgebraId_ne_zero : heisenbergAlgebraId.toLinearMap ≠ 0 := by
  intro h
  have h' := LinearMap.congr_fun h (show heisenbergAlgebra.carrier from Pi.single 1 1)
  exact (Pi.single_ne_zero_iff.2 one_ne_zero : (Pi.single 1 1 : Klein → ℚ) ≠ 0) h'

/-- The automorphism `(-1)^f` of `ℤ` (written multiplicatively) attached to `f : ℤ/2`. -/
def signAut (f : Multiplicative (ZMod 2)) : Multiplicative ℤ ≃* Multiplicative ℤ :=
  if Multiplicative.toAdd f = 1 then MulEquiv.inv (Multiplicative ℤ) else MulEquiv.refl _

/-- `signAut` is an action: `(-1)^{f + h} = (-1)^f ∘ (-1)^h`. -/
theorem signAut_mul (f h : Multiplicative (ZMod 2)) (b : Multiplicative ℤ) :
    signAut (f * h) b = signAut f (signAut h b) := by
  have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  have h01 : ((0 : ZMod 2) = 1) = False := by decide
  rcases two (Multiplicative.toAdd f) with hf | hf <;>
    rcases two (Multiplicative.toAdd h) with hh | hh <;>
    simp [signAut, toAdd_mul, hf, hh, h11, h01]

/-- The transport system of the sign action of `ℤ/2` on the constant family `Z_g = ℤ`:
`i_{f,g} = j_{f,g} = (-1)^f`. The generator acts by inversion, so the transports are not
identities. -/
def signTransport : ExtensionTransport (Multiplicative (ZMod 2)) (fun _ => Multiplicative ℤ) where
  i f _ := signAut f
  j f _ := signAut f
  i_mul f h _ b := heq_of_eq (by rw [mul_comm f h, signAut_mul])
  j_mul f h _ b := heq_of_eq (signAut_mul f h b)
  i_comm_j f h _ b := heq_of_eq (by rw [← signAut_mul, ← signAut_mul, mul_comm])

/-- The generator's transport `i_{1,g}` is inversion, not the identity. -/
theorem signTransport_i_ne_refl (g : Multiplicative (ZMod 2)) :
    signTransport.i (Multiplicative.ofAdd 1) g (Multiplicative.ofAdd 1) ≠
      Multiplicative.ofAdd 1 := by
  simp [signTransport, signAut]
  decide

end RT.Witnesses.CategoryTheory.Monoidal.Action.VecG

