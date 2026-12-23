import Canon.Lemmas.Hopf.AntipodeUnique
import Canon.Lemmas.Hopf.FunctionGroup
import Canon.Published3.Hopf.HopfStarAlgebra
import Canon.RingTheory.HopfAlgebra.Ribbon.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Tests for Hopf *-algebras

The functions on a finite group `G` form a Hopf *-algebra with `f*(g) = conj f(g⁻¹)`, also when `G`
is not commutative; with `f*(g) = conj f(g)` they do not, if `G` is the symmetric group of three
letters. The condition on the antipode follows from the other two, and the quasitriangular Hopf
*-algebras of the library are the Hopf *-algebras with a unitary R-matrix.
-/

namespace Published3.HopfStarAlgebraSanity

open TensorProduct Coalgebra HopfAlgebra

section General

variable {k A : Type*} [CommRing k] [StarRing k] [Ring A] [HopfAlgebra k A] [StarRing A]
  [StarModule k A]

/-- If `Δ(x) = ∑ aᵢ ⊗ bᵢ`, then `Δ(x*) = ∑ bᵢ* ⊗ aᵢ*`. -/
theorem comul_star_of_comul_eq (h : IsHopfStarAlgebra k A) {ι : Type*} (s : Finset ι) (a b : ι → A)
    {x : A} (hx : comul (R := k) x = ∑ i ∈ s, a i ⊗ₜ[k] b i) :
    comul (R := k) (star x) = ∑ i ∈ s, star (b i) ⊗ₜ[k] star (a i) := by
  rw [h.comul_star, hx, star_sum, map_sum]
  rfl

/-- The condition on the antipode follows from those on the counit and the coproduct. -/
theorem isHopfStarAlgebra_iff : IsHopfStarAlgebra k A ↔
    (∀ x : A, counit (R := k) (star x) = star (counit (R := k) x)) ∧
      ∀ x : A, comul (R := k) (star x) = TensorProduct.comm k A A (star (comul (R := k) x)) := by
  refine ⟨fun h => ⟨h.counit_star, h.comul_star⟩, fun ⟨hε, hΔ⟩ => ⟨hε, hΔ, fun x => ?_⟩⟩
  let S : A →ₗ[k] A :=
    { toFun := fun x => star (antipode k (star x))
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  have key : antipode k (A := A) = S := by
    refine Hopf.antipode_unique (mul_antipode_rTensor_comul) (LinearMap.ext fun x => ?_)
    have hx : ∀ t : A ⊗[k] A, LinearMap.mul' k A (S.lTensor A t) =
        star (LinearMap.mul' k A ((antipode k).rTensor A (TensorProduct.comm k A A (star t)))) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht, star_add]
      | tmul a b => simp [S]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hx, ← hΔ, mul_antipode_rTensor_comul_apply, hε]
    simp [algebraMap_star_comm]
  have hx : antipode k x = star (antipode k (star x)) := LinearMap.congr_fun key x
  rw [hx, star_star]

/-- A quasitriangular Hopf *-algebra of the library is a Hopf *-algebra with a universal R-matrix
`R` that is unitary, `R* R = 1` for `(x ⊗ y)* = y* ⊗ x*`. -/
theorem isQuasitriangularStar_iff (R : A ⊗[k] A) : IsQuasitriangularStar R ↔
    IsHopfStarAlgebra k A ∧ IsQuasitriangular R ∧ TensorProduct.comm k A A (star R) * R = 1 :=
  ⟨fun h => ⟨⟨h.counit_star, h.comul_star, h.antipode_star⟩, h.isQuasitriangular,
      h.tensorStar_mul_self⟩,
    fun ⟨h, hR, hu⟩ => ⟨hR, h.counit_star, h.comul_star, h.antipode_star, hu⟩⟩

/-- The complex numbers are a Hopf *-algebra over themselves, with conjugation as the star. -/
theorem isHopfStarAlgebra_complex : IsHopfStarAlgebra ℂ ℂ :=
  isHopfStarAlgebra_iff.2 ⟨fun _ => rfl, fun z => by
    rw [CommSemiring.comul_apply, CommSemiring.comul_apply, star_tmul, TensorProduct.comm_tmul,
      star_one, show star z = star z • (1 : ℂ) by simp, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']⟩

end General

section Functions

variable (G : Type*) [Group G] [Fintype G] [DecidableEq G]

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

/-- The complex functions on a finite group, with the star `f*(g) = conj f(g⁻¹)`. -/
def Functions : Type _ := G → ℂ

noncomputable instance : CommRing (Functions G) := inferInstanceAs (CommRing (G → ℂ))

noncomputable instance : HopfAlgebra ℂ (Functions G) := inferInstanceAs (HopfAlgebra ℂ (G → ℂ))

noncomputable instance : StarRing (Functions G) where
  star f := fun g => star (f g⁻¹)
  star_involutive f := by funext g; simp
  star_mul f f' := by funext g; exact star_mul _ _
  star_add f f' := by funext g; exact star_add _ _

instance : StarModule ℂ (Functions G) where
  star_smul c f := by funext g; exact star_smul c (f g⁻¹)

/-- The functions that are `1` at one element of the group and `0` at the others. -/
noncomputable def deltas : Module.Basis G ℂ (Functions G) := Pi.basisFun ℂ G

variable {G}

/-- The value at `(x, y)` of `t*`, for `t` in the tensor square, a function of two variables. -/
theorem repr_comm_star (t : Functions G ⊗[ℂ] Functions G) (x y : G) :
    ((deltas G).tensorProduct (deltas G)).repr
        (TensorProduct.comm ℂ (Functions G) (Functions G) (star t)) (x, y) =
      star (((deltas G).tensorProduct (deltas G)).repr t (y⁻¹, x⁻¹)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    rw [star_add, map_add, map_add, Finsupp.add_apply, hs, ht, map_add, Finsupp.add_apply,
      star_add]
  | tmul a b =>
    exact (Hadic.FunctionMonoid.repr_tmul _ _ _ _).trans
      ((star_mul _ _).symm.trans (congrArg star (Hadic.FunctionMonoid.repr_tmul _ _ _ _).symm))

/-- The functions on a finite group are a Hopf *-algebra with `f*(g) = conj f(g⁻¹)`. -/
theorem isHopfStarAlgebra_functions : IsHopfStarAlgebra ℂ (Functions G) :=
  isHopfStarAlgebra_iff.2 ⟨fun f => congrArg (fun g => star (f g)) inv_one, fun f => by
    refine Module.Basis.ext_elem ((deltas G).tensorProduct (deltas G)) fun ⟨x, y⟩ => ?_
    rw [repr_comm_star]
    refine (Hadic.FunctionMonoid.repr_comul _ x y).trans ?_
    refine Eq.trans ?_ (congrArg star (Hadic.FunctionMonoid.repr_comul f y⁻¹ x⁻¹).symm)
    exact congrArg (fun g => star (f g)) (mul_inv_rev x y)⟩

/-- With the pointwise star, `f*(g) = conj f(g)`, the functions on the symmetric group of three
letters are not a Hopf *-algebra: their star preserves the coproduct. -/
theorem not_isHopfStarAlgebra_perm : ¬ IsHopfStarAlgebra ℂ (Equiv.Perm (Fin 3) → ℂ) := fun h => by
  let x : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let y : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hxy : x * y ≠ y * x := by decide
  let f : Equiv.Perm (Fin 3) → ℂ := Pi.single (x * y) 1
  have hs : ∀ t : (Equiv.Perm (Fin 3) → ℂ) ⊗[ℂ] (Equiv.Perm (Fin 3) → ℂ),
      ((Pi.basisFun ℂ _).tensorProduct (Pi.basisFun ℂ _)).repr
        (TensorProduct.comm ℂ _ _ (star t)) (x, y) =
      star (((Pi.basisFun ℂ _).tensorProduct (Pi.basisFun ℂ _)).repr t (y, x)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht =>
      rw [star_add, map_add, map_add, Finsupp.add_apply, hs, ht, map_add, Finsupp.add_apply,
        star_add]
    | tmul a b =>
      exact (Hadic.FunctionMonoid.repr_tmul _ _ _ _).trans
        ((star_mul _ _).symm.trans (congrArg star (Hadic.FunctionMonoid.repr_tmul _ _ _ _).symm))
  have e := congrArg (fun t => ((Pi.basisFun ℂ _).tensorProduct (Pi.basisFun ℂ _)).repr t (x, y))
    (h.comul_star f)
  rw [hs] at e
  have e' : star f (x * y) = star (f (y * x)) :=
    (Hadic.FunctionMonoid.repr_comul (star f) x y).symm.trans
      (e.trans (congrArg star (Hadic.FunctionMonoid.repr_comul f y x)))
  simp [f, hxy.symm] at e'

end Functions

end Published3.HopfStarAlgebraSanity
