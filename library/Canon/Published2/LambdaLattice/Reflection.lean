/-
The reflection of a standard λ-lattice.
-/
import Canon.Lemmas.LambdaLattice.Reflection
import Canon.Lemmas.Links2.LambdaLattice.MultiStep

/-!
# The reflection of a standard λ-lattice

In the Jones tower of a subfactor the modular conjugation `J` of the level `k` exchanges the
relative commutants on its two sides: `x ↦ J x* J` is an anti-isomorphism of the relative commutant
of the level `0` in the level `k` onto that of the level `k` in the level `2 k`. It can be written
with the Jones projections and the conditional expectations alone.

## Main definition

* `Published2.LambdaLattice.reflection L hL k`: this anti-isomorphism.
-/

namespace Published2.LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The **reflection** of a standard λ-lattice with modulus `d` at the level `k`: the
anti-isomorphism of star-algebras from `A 0 k` onto `A k (2 k)` that sends `x` to `d ^ (2 k)` times
the expectation onto `A k (2 k)` of `x f`, where `f` is the Jones projection of the `k`-step
inclusion of the level `0` in the level `k`. For the relative commutants of a subfactor it is
`x ↦ J x* J` for the modular conjugation `J` of the level `k`.

See more: jones-penneys-embedding-theorem-finite p.6
Convention: an anti-isomorphism is an isomorphism onto the opposite algebra. -/
noncomputable def reflection (L : LambdaLattice 𝔄) (hL : L.IsStandard) (k : ℕ) :
    L.alg 0 k ≃⋆ₐ[ℂ] (L.alg k (2 * k))ᵐᵒᵖ :=
  have h : ∀ x : 𝔄, (L.modulus : ℂ) ^ (2 * k) •
      L.cond k (2 * k) (x * multiStepJonesProjection (L.modulus : ℂ) L.e 0 k) = L.reflect k x :=
    fun x => by rw [multiStepJonesProjection_zero_left, pow_mul]; rfl
  StarAlgEquiv.ofBijective (F := L.alg 0 k →⋆ₐ[ℂ] (L.alg k (2 * k))ᵐᵒᵖ)
    { toFun := fun x => .op ⟨(L.modulus : ℂ) ^ (2 * k) •
        L.cond k (2 * k) (x * multiStepJonesProjection (L.modulus : ℂ) L.e 0 k),
          (L.alg k (2 * k)).smul_mem (L.cond_mem _ _ _) _⟩
      map_one' := congrArg MulOpposite.op (Subtype.ext ((h 1).trans (L.reflect_one k)))
      map_mul' := fun x y => congrArg MulOpposite.op (Subtype.ext ((h _).trans
        ((hL.reflect_mul x.2 y.2).trans (congrArg₂ (· * ·) (h y).symm (h x).symm))))
      map_zero' := congrArg MulOpposite.op (Subtype.ext ((h 0).trans (map_zero _)))
      map_add' := fun x y => congrArg MulOpposite.op (Subtype.ext ((h _).trans
        ((map_add _ _ _).trans (congrArg₂ (· + ·) (h x).symm (h y).symm))))
      commutes' := fun c => congrArg MulOpposite.op (Subtype.ext ((h _).trans (by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, SetLike.val_smul,
          SetLike.val_smul, map_smul]
        exact congrArg _ (L.reflect_one k))))
      map_star' := fun x => congrArg MulOpposite.op (Subtype.ext ((h _).trans
        ((hL.reflect_star x.2).trans (congrArg star (h x).symm)))) }
    ⟨fun x y hxy => Subtype.ext (L.reflect_injective x.2 y.2
      ((h x).symm.trans ((congrArg (fun z => (z.unop : 𝔄)) hxy).trans (h y)))), fun w => by
      obtain ⟨x, hx, hxw⟩ := L.exists_reflect_eq_of_mem w.unop.2
      exact ⟨⟨x, hx⟩, congrArg MulOpposite.op (Subtype.ext ((h x).trans hxw))⟩⟩

end Published2.LambdaLattice
