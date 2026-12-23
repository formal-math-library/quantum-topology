/-
Tests for conjugate algebras and cochains in graded vector spaces.
-/
import Canon.CategoryTheory.Monoidal.Action.VecG
import Canon.Lemmas.TensorCat.GroupTheoretical.ConjugateAlgebra
import Canon.Lemmas.TensorCat.GroupTheoretical.TwistedGroupAlgebraLink
import Canon.Lemmas.TensorCat.VecG.SmallCocycles
import Canon.TensorCat.VecG.ConjugateCochain
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for `δ_g^* ⊗ A ⊗ δ_g` and the conjugate cochain

* The basis vectors of the conjugate algebra have the degrees `g⁻¹ x g`; for a transposition
  conjugated by a three-cycle this is not `g x g⁻¹`.
* The conjugate cochain: for `ω = 1` it is the cochain at the conjugated arguments, the
  conjugate cocycle of the library, for `g = 1`
  and normalized `ω` it is the cochain; it trivializes `ω` again, and the conjugate algebra is
  its twisted group algebra up to a rescaling of the basis; on the group with three elements it
  differs from the bare substitution, and its values at mixed pairs fix the order of the
  arguments.
* Under the inverse sign of the coboundary it is `φ ↦ φ^g Υ_g`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace TensorCat

namespace VecG

namespace ConjugateCochainSanity

open SmallCocycles

section General

variable {k : Type} [Field k] {G : Type} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The basis of the conjugate algebra is that of the algebra, in the degrees `g⁻¹ x g`. -/
theorem conjugateAlgebra_deg (g : G) (A : Mon (VecG k ω)) :
    ∃ e : A.X.ι ≃ (conjugateAlgebra g A).X.ι,
      ∀ i, (conjugateAlgebra g A).X.deg (e i) = g⁻¹ * A.X.deg i * g :=
  ⟨{ toFun := fun i => ((PUnit.unit, i), PUnit.unit)
     invFun := fun q => q.1.2
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

/-- For `ω = 1` the conjugate cochain is the cochain at the conjugated arguments. -/
theorem conjugateCochain_one {L L' : Subgroup G} (g : G) (ψ : L → L → kˣ)
    (hL : L' ≤ L.map (MulAut.conj g⁻¹).toMonoidHom) (a b : L') :
    conjugateCochain (1 : groupCohomology.mulCocycles₃ G kˣ) g ψ hL a b =
      ψ ⟨g * a * g⁻¹, conj_mem hL a⟩ ⟨g * b * g⁻¹, conj_mem hL b⟩ := by
  simp [conjugateCochain]

/-- For normalized `ω` conjugation by `1` does nothing. -/
theorem conjugateCochain_one_elem (hω : groupCohomology.IsNormalizedMulCocycle₃ ω.1)
    {L : Subgroup G} (ψ : L → L → kˣ) (hL : L ≤ L.map (MulAut.conj (1 : G)⁻¹).toMonoidHom)
    (a b : L) : conjugateCochain ω 1 ψ hL a b = ψ a b := by
  simp [conjugateCochain, hω.2, hω.map_one_fst, hω.map_one_thd]

/-- For `ω = 1` the conjugate cochain is the library's conjugate cocycle by `g⁻¹`. -/
theorem conjugateCochain_one_eq_conjugateCocycle (L : Subgroup G) (g : G) (ψ : L → L → kˣ)
    (a b : L.map (MulAut.conj g⁻¹ : G →* G)) :
    conjugateCochain (1 : groupCohomology.mulCocycles₃ G kˣ) g ψ le_rfl a b =
      L.conjugateCocycle g⁻¹ (fun p => ψ p.1 p.2) (a, b) := by
  have h : ∀ x : L.map (MulAut.conj g⁻¹ : G →* G),
      (⟨g * x * g⁻¹, conj_mem le_rfl x⟩ : L) =
        (MulEquiv.subgroupMap (MulAut.conj g⁻¹) L).symm x := fun x => by
    apply Subtype.ext
    show g * (x : G) * g⁻¹ = _
    have hx := congrArg Subtype.val ((MulEquiv.subgroupMap (MulAut.conj g⁻¹) L).apply_symm_apply x)
    simp only [MulEquiv.coe_subgroupMap_apply, MulAut.conj_apply, inv_inv] at hx
    rw [← hx]
    simp [mul_assoc]
  show ψ _ _ * _ = ψ _ _
  rw [← h a, ← h b]
  simp
variable {L L' : Subgroup G} [Finite L] (g : G) (ψ : L → L → kˣ)

omit [Finite L] in
/-- The conjugate of a twisted cochain is twisted. -/
theorem isTwistedCochain_conjugateCochain (hψ : IsTwistedCochain ω L ψ)
    (hL : L' = L.map (MulAut.conj g⁻¹).toMonoidHom) :
    IsTwistedCochain ω L' (conjugateCochain ω g ψ hL.le) :=
  VecG.isTwistedCochain_conjugateCochain ω g hψ hL.le

omit [Finite L] in
/-- Translation to the inverse coboundary sign: a cochain `φ` with
`φ(b,c) φ(ab,c)⁻¹ φ(a,bc) φ(a,b)⁻¹ = ω(a,b,c)` has `φ⁻¹` as a twisted cochain, and the conjugate
of `φ⁻¹` is the inverse of `φ^g` times `Υ_g`, where
`Υ_g (a,b) = ω(gag⁻¹, gbg⁻¹, g) ω(g,a,b) / ω(gag⁻¹, g, b)`. -/
theorem conjugateCochain_inverse_sign (φ : L → L → kˣ)
    (hφ : ∀ a b c : L, φ b c * (φ (a * b) c)⁻¹ * φ a (b * c) * (φ a b)⁻¹ = ω.1 a b c)
    (hL : L' ≤ L.map (MulAut.conj g⁻¹).toMonoidHom) :
    IsTwistedCochain ω L φ⁻¹ ∧ ∀ a b : L', (conjugateCochain ω g φ⁻¹ hL a b)⁻¹ =
      φ ⟨g * a * g⁻¹, conj_mem hL a⟩ ⟨g * b * g⁻¹, conj_mem hL b⟩ *
        (ω.1 (g * a * g⁻¹) (g * b * g⁻¹) g * ω.1 g a b / ω.1 (g * a * g⁻¹) g b) := by
  refine ⟨fun a b c => ?_, fun a b => ?_⟩
  · rw [← hφ a b c]
    simp only [Pi.inv_apply]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · simp only [conjugateCochain, Pi.inv_apply]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_div]
    abel

/-- The conjugate cochain gives, up to rescaling, the products of the basis vectors of the
conjugate algebra. -/
theorem exists_basis_mul_conjugateAlgebra (hω : groupCohomology.IsNormalizedMulCocycle₃ ω.1)
    (hψ : IsTwistedCochain ω L ψ) (hL : L' = L.map (MulAut.conj g⁻¹).toMonoidHom) :
    ∃ (e : L' ≃ (conjugateAlgebra g (twistedGroupAlgebra ω L ψ hψ)).X.ι) (c : L' → kˣ),
      ∀ a b : L', (conjugateAlgebra g (twistedGroupAlgebra ω L ψ hψ)).X.deg (e a) = a ∧
        mat μ[(conjugateAlgebra g (twistedGroupAlgebra ω L ψ hψ)).X] (e a, e b) (e (a * b)) *
            (c (a * b) : k) =
          conjugateCochain ω g ψ hL.le a b * (c a * c b) := by
  have hA := isTwistedGroupAlgebra_twistedGroupAlgebra ω L ψ hψ
  refine ⟨_, fun a => groupCohomology.algebraShift ω.1 g a, fun a b =>
    ⟨(hA.conjugate g hL).deg_eq a, ?_⟩⟩
  rw [(hA.conjugate g hL).mat_mul a b]
  exact congrArg Units.val
    (RightAction.IsTwistedGroupAlgebra.conjugateCochain_mul_algebraShift hω ψ g hL.le a b)

end General

/-- On the group with three elements the conjugate of `lopsided` by the square of the generator
takes the value `4` at the pair of generators, where the bare substitution gives `1`. -/
theorem conjugateCochain_lopsidedTop
    (hL : (⊤ : Subgroup (Multiplicative (ZMod 3))) ≤
      (⊤ : Subgroup (Multiplicative (ZMod 3))).map (MulAut.conj (gen₃ * gen₃)⁻¹).toMonoidHom) :
    (conjugateCochain boundary₃ (gen₃ * gen₃) lopsidedTop hL ⟨gen₃, trivial⟩ ⟨gen₃, trivial⟩ : ℚ) =
        4 ∧
      lopsidedTop ⟨gen₃, trivial⟩ ⟨gen₃, trivial⟩ = 1 := by
  have e : gen₃ * gen₃ * gen₃ = 1 := by decide
  have e' : gen₃ * (gen₃ * gen₃) = 1 := by decide
  have i : (gen₃ * gen₃)⁻¹ = gen₃ := by decide
  have n1 : gen₃ ≠ gen₃ * gen₃ := by decide
  have n2 : gen₃ * gen₃ ≠ gen₃ := by decide
  have n3 : (1 : Multiplicative (ZMod 3)) ≠ gen₃ * gen₃ := by decide
  have n4 : (1 : Multiplicative (ZMod 3)) ≠ gen₃ := by decide
  simp [conjugateCochain, boundary₃, lopsidedTop, lopsided, e, e', i,
    n1, n2, n3, n4]
  norm_num

/-- At pairs of different elements: conjugation of `lopsided` by the square of the generator takes
the value `4` at `(gen, gen²)` and `2` at `(gen², gen)`. -/
theorem conjugateCochain_lopsidedTop_mixed
    (hL : (⊤ : Subgroup (Multiplicative (ZMod 3))) ≤
      (⊤ : Subgroup (Multiplicative (ZMod 3))).map (MulAut.conj (gen₃ * gen₃)⁻¹).toMonoidHom) :
    (conjugateCochain boundary₃ (gen₃ * gen₃) lopsidedTop hL ⟨gen₃, trivial⟩
        ⟨gen₃ * gen₃, trivial⟩ : ℚ) = 4 ∧
      (conjugateCochain boundary₃ (gen₃ * gen₃) lopsidedTop hL ⟨gen₃ * gen₃, trivial⟩
        ⟨gen₃, trivial⟩ : ℚ) = 2 := by
  have e : gen₃ * gen₃ * gen₃ = 1 := by decide
  have e' : gen₃ * (gen₃ * gen₃) = 1 := by decide
  have i : (gen₃ * gen₃)⁻¹ = gen₃ := by decide
  have n1 : gen₃ ≠ gen₃ * gen₃ := by decide
  have n2 : gen₃ * gen₃ ≠ gen₃ := by decide
  have n3 : (1 : Multiplicative (ZMod 3)) ≠ gen₃ * gen₃ := by decide
  have n4 : (1 : Multiplicative (ZMod 3)) ≠ gen₃ := by decide
  have q : gen₃ * gen₃ * (gen₃ * gen₃) = gen₃ := by decide
  constructor <;>
    simp [conjugateCochain, boundary₃, lopsidedTop, lopsided, e, e', i, n1, n2, n3, n4, q]
  norm_num

/-- Conjugating the transposition `(0 1)` by the three-cycle gives a basis vector of degree
`c⁻¹ (0 1) c`, and none of degree `c (0 1) c⁻¹`. -/
theorem conjugateAlgebra_perm :
    ∀ hψ : IsTwistedCochain (1 : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ)
        (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)) 1,
      (∃ i, (conjugateAlgebra (finRotate 3) (twistedGroupAlgebra _ _ 1 hψ)).X.deg i =
          (finRotate 3)⁻¹ * Equiv.swap 0 1 * finRotate 3) ∧
        ∀ i, (conjugateAlgebra (finRotate 3) (twistedGroupAlgebra _ _ 1 hψ)).X.deg i ≠
          finRotate 3 * Equiv.swap 0 1 * (finRotate 3)⁻¹ := by
  intro hψ
  refine ⟨⟨((PUnit.unit, (⟨Equiv.swap 0 1, MulAction.mem_stabilizer_iff.mpr (by decide)⟩ :
    MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3))), PUnit.unit), rfl⟩, ?_⟩
  rintro ⟨⟨⟨⟩, (x : MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3))⟩, ⟨⟩⟩
  change (finRotate 3)⁻¹ * (x : Equiv.Perm (Fin 3)) * finRotate 3 ≠ _
  have key : ∀ σ : Equiv.Perm (Fin 3), σ 2 = 2 →
      (finRotate 3)⁻¹ * σ * finRotate 3 ≠ finRotate 3 * Equiv.swap 0 1 * (finRotate 3)⁻¹ := by
    decide
  exact key _ (MulAction.mem_stabilizer_iff.mp x.2)

end ConjugateCochainSanity

end VecG

end TensorCat

end
