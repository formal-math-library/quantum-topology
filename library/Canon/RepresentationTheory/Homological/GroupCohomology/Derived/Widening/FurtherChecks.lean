import Canon.RepresentationTheory.Homological.GroupCohomology.Derived
import Mathlib.RepresentationTheory.Homological.Resolution

universe u

namespace Canon.GroupCohomologyDerived.Widening

variable {k G : Type u} [CommRing k] [Group G]

/-- The differential of Mathlib's standard complex `Rep.standardComplex k G` on a basis tuple
`(c₀,…,c_{n+1})` of `P_{n+1} = k[G^{n+2}]` is the alternating sum of the coordinate deletions:
`d_{n+1}(c₀,…,c_{n+1}) = Σ_p (-1)^p (c₀,…,ĉ_p,…,c_{n+1})`, the deletion of coordinate `p` being
`c ∘ p.succAbove`. This is Milne's rule `d_r(g₀,…,g_r) = Σ (-1)ⁱ (g₀,…,ĝᵢ,…,g_r)` at `r = n + 1`.
Widths: coefficients in any commutative ring `k` (Milne: `ℤ`); `G` any group in universe `u`;
the rule is stated on the basis elements `single c 1`, which determine the `k`-linear map.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Sharifi, Group and Galois Cohomology, §1.3 opening and Definition 1.3.1; Wiese,
Computational Arithmetic of Modular Forms, arXiv:1809.04645.
Catalogue: nt-con-bar-resolution. -/
theorem standardComplex_d_single_one :
    ∀ (n : ℕ) (c : Fin (n + 2) → G),
      ((Rep.standardComplex k G).d (n + 1) n).hom (MonoidAlgebra.single c 1) =
        ∑ p : Fin (n + 2), MonoidAlgebra.single (c ∘ p.succAbove) ((-1 : k) ^ p.val) := by
  intro n c
  have hd := Rep.standardComplex.d_apply (k := k) (G := G) (n := n) (MonoidAlgebra.single c 1)
  rw [Rep.standardComplex.d_of] at hd
  exact hd

/-- The action of `G` on the term `P_n = k[G^{n+1}]` of Mathlib's standard complex
`Rep.standardComplex k G` is diagonal on basis tuples: `g · (c₀,…,c_n) = (g c₀,…,g c_n)`.
This is Milne's `g(g₀,…,g_r) = (gg₀,…,gg_r)`.
Widths: coefficients in any commutative ring `k` (Milne: `ℤ`); `G` any group in universe `u`.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Sharifi, Group and Galois Cohomology, §1.3 opening and Definition 1.3.1; Wiese,
Computational Arithmetic of Modular Forms, arXiv:1809.04645.
Catalogue: nt-con-bar-resolution. -/
theorem standardComplex_ρ_single_one :
    ∀ (n : ℕ) (g : G) (c : Fin (n + 1) → G),
      ((Rep.standardComplex k G).X n).ρ g (MonoidAlgebra.single c 1) =
        MonoidAlgebra.single (fun i => g * c i) 1 := by
  intro n g c
  exact Representation.ofMulAction_single g c 1

/-- Milne's case `k = ℤ` of `standardComplex_d_single_one`, in degree `2 → 1`:
`d₂(g₀,g₁,g₂) = (g₁,g₂) - (g₀,g₂) + (g₀,g₁)`.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Sharifi, Group and Galois Cohomology, §1.3 opening and Definition 1.3.1; Wiese,
Computational Arithmetic of Modular Forms, arXiv:1809.04645.
Catalogue: nt-con-bar-resolution. -/
theorem standardComplex_d_two_int {H : Type} [Group H] (g₀ g₁ g₂ : H) :
    ((Rep.standardComplex ℤ H).d 2 1).hom (MonoidAlgebra.single ![g₀, g₁, g₂] 1) =
      (MonoidAlgebra.single ![g₁, g₂] (1 : ℤ) - MonoidAlgebra.single ![g₀, g₂] (1 : ℤ) +
        MonoidAlgebra.single ![g₀, g₁] (1 : ℤ) : MonoidAlgebra ℤ (Fin 2 → H)) := by
  refine (standardComplex_d_single_one (k := ℤ) 1 ![g₀, g₁, g₂]).trans ?_
  have h0 : (![g₀, g₁, g₂] ∘ (0 : Fin 3).succAbove) = ![g₁, g₂] := by
    funext i; fin_cases i <;> rfl
  have h1 : (![g₀, g₁, g₂] ∘ (1 : Fin 3).succAbove) = ![g₀, g₂] := by
    funext i; fin_cases i <;> rfl
  have h2 : (![g₀, g₁, g₂] ∘ (2 : Fin 3).succAbove) = ![g₀, g₁] := by
    funext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_three, h0, h1, h2, sub_eq_add_neg, ← MonoidAlgebra.single_neg]
  norm_num

end Canon.GroupCohomologyDerived.Widening
