import Canon.Subfactor.JonesTower

/-!
# Bases of a subfactor, through the first Jones projection

Let `N ⊆ M` be factors of type II₁ of finite index, `e₁` the first Jones projection and
`M₁ = ⟨M, e₁⟩` the basic construction. A finite subset `s` of `M` is a basis of `M` over `N`
(Pimsner and Popa) when `∑ b ∈ s, b * e₁ * star b = 1` in `M₁`.

Here the Jones tower is realised on the Hilbert space on which `M` acts, so that the elements
of `M`, the Jones projection and the unit of `M₁` are operators on one space and the sum needs
no identification.

## Main definitions

* `Subfactor.IsJonesTowerOn N M L e tr`: the von Neumann algebras `L k`, the operators `e k`
  and the functional `tr` form a Jones tower of `N ⊆ M` on the Hilbert space of `M`, starting
  with `N` and `M` themselves.
* `Subfactor.IsJonesBasis N M s`: the finite set `s` is a basis of `M` over `N`.
-/

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The von Neumann algebras `L 0 ⊆ L 1 ⊆ ⋯` on `H`, the operators `e k` on `H` and the linear
functional `tr` form a Jones tower of `N ⊆ M` on the Hilbert space `H` of `M`: they form the
Jones tower of `N ⊆ M`, the first two levels are `N` and `M` themselves, and `tr` restricts to
a trace of every level. -/
def IsJonesTowerOn (N M : VonNeumannAlgebra H) (L : ℕ → VonNeumannAlgebra H)
    (e : ℕ → H →L[ℂ] H) (tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ) : Prop :=
  IsJonesTower N M (fun k => (L k).toStarSubalgebra) e tr ∧ L 0 = N ∧ L 1 = M ∧
    ∀ k, (L k).IsTrace (fun x => tr x)

/-- The finite set `s` of operators is a basis of `M` over `N`, in the form with the Jones
projection: `s` lies in `M`, and `∑ b ∈ s, b * e 1 * star b = 1` for the first Jones projection
`e 1` of a Jones tower `N = L 0 ⊆ M = L 1 ⊆ L 2 ⊆ ⋯` of von Neumann algebras on the Hilbert
space of `M`. A tower exists only for factors `N ⊆ M` of type II₁ of finite index; for other
pairs no set is a basis.

See more: jones-planar-algebras-i p.82
See more: jones-planar-algebras-i p.81
See more: jones-planar-algebras-i p.82
Convention: the tower is taken on the Hilbert space `H` of `M`, where every inclusion of II₁ factors of finite index has one, and the condition is the same for all of them; the sum is formed among the operators on `H`, whose unit is the unit of `L 2`; outside that domain no set is a basis. -/
def IsJonesBasis (N M : VonNeumannAlgebra H) (s : Finset (H →L[ℂ] H)) : Prop :=
  (↑s : Set (H →L[ℂ] H)) ⊆ M ∧
    ∃ (L : ℕ → VonNeumannAlgebra H) (e : ℕ → H →L[ℂ] H) (tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ),
      IsJonesTowerOn N M L e tr ∧ ∑ b ∈ s, b * e 1 * star b = 1

end Subfactor
