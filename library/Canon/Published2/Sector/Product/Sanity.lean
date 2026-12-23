/-
Tests for the product of amplified endomorphisms.
-/
import Canon.Published2.Sector.Basic.Sanity
import Canon.Published2.Sector.Product

/-!
# Tests for the product of amplified endomorphisms

For the endomorphisms of an algebra the product is the composite, in the stated order. It is
associative, and the identity is its unit.
-/

namespace Published2.AmplifiedEndProductSanity

open AmplifiedEndSanity

universe w u

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- Value. The product of two endomorphisms `φ` and `ψ` of `A` is the composite `ψ ∘ φ`. -/
theorem comp_ofEndo (φ ψ : A →ₐ[k] A) (a : A) (i j : ((ofEndo φ).comp (ofEndo ψ)).index) :
    (ofEndo φ).comp (ofEndo ψ) a i j = ψ (φ a) :=
  rfl

/-- Property. The first factor is applied first: the product of `ρ` and `σ` is zero at each element
of `A` at which `ρ` is zero. -/
theorem comp_eq_zero {ρ σ : AmplifiedEnd k A} {a : A} (h : ρ a = 0) : ρ.comp σ a = 0 := by
  ext i j
  refine (congrArg (fun x => σ x i.2 j.2) (congrFun (congrFun h i.1) j.1)).trans ?_
  exact congrFun (congrFun (map_zero σ.toHom) _) _

/-- Property. The identity is a unit for the product, up to the names of the indices. -/
theorem id_comp_and_comp_id (ρ : AmplifiedEnd k A) (a : A) (i j : ρ.index) :
    (AmplifiedEnd.id k A).comp ρ a ((), i) ((), j) = ρ a i j ∧
      ρ.comp (AmplifiedEnd.id k A) a (i, ()) (j, ()) = ρ a i j :=
  ⟨rfl, rfl⟩

/-- Property. The product is associative, up to the names of the indices. -/
theorem comp_assoc (ρ σ τ : AmplifiedEnd k A) (a : A) (i i' : ρ.index) (j j' : σ.index)
    (l l' : τ.index) : (ρ.comp σ).comp τ a ((i, j), l) ((i', j'), l') =
      ρ.comp (σ.comp τ) a (i, j, l) (i', j', l') :=
  rfl

/-- Property. An intertwiner from the identity to itself commutes with every matrix of its size:
the intertwiners are the elements of the centre of `A`. -/
theorem intertwiners_id_comm {s : Matrix (AmplifiedEnd.id k A).index (AmplifiedEnd.id k A).index A}
    (hs : s ∈ (AmplifiedEnd.id k A).intertwiners (AmplifiedEnd.id k A))
    (t : Matrix (AmplifiedEnd.id k A).index (AmplifiedEnd.id k A).index A) : s * t = t * s := by
  have h := (mem_intertwiners_ofEndo (AlgHom.id k A) (AlgHom.id k A) (s () ())).1 hs (t () ())
  exact (entry_mul (s () ()) (t () ())).trans ((congrArg entry h).trans (entry_mul _ _).symm)

end Published2.AmplifiedEndProductSanity
