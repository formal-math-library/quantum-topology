/-
Lusztig's bilinear form on the idempotented quantum group.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedFormCoreExists

/-!
# Lusztig's bilinear form on the idempotented quantum group `U̇`

Lusztig's form on `U̇` is the bilinear form with values in `ℚ(q)` for which distinct weight spaces
`1_μ U̇ 1_λ` are orthogonal, the generators `E_i` and `F_i` are adjoint to each other up to powers
of `q`, and which restricts on the products of the `E_i` to Lusztig's form of the algebra `f`.

## Main definitions

* `QuantumGroup.Udot.IsLusztigForm C α h B`: the family `B` of bilinear forms on the weight
  spaces `1_mu U̇ 1_lam` has the properties that characterise Lusztig's form of `U̇`.
* `QuantumGroup.Udot.exists_isLusztigForm`: a family with these properties exists when the simple
  coroots and the simple roots pair to the Cartan matrix.
* `QuantumGroup.Udot.form C α h lam mu`: Lusztig's form of `U̇` on the weight space
  `1_mu U̇ 1_lam`.

The element `E_{±i₁} ⋯ E_{±iₘ} 1_lam` of a word is `QuantumGroup.Udot.wordClass`, in
`Canon.Lemmas.QuantumGroup.IdempotentedFormCore`.
-/

namespace QuantumGroup

namespace Udot

open UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The properties that characterise Lusztig's bilinear form on `U̇`, for a family `B` of
`ℚ(q)`-bilinear forms on the weight spaces `1_mu U̇ 1_lam`.  Write `(x, y)` for `B lam mu x y`,
`q_i = q ^ d i`, and `E_{1 i} = E_i`, `E_{-1 i} = F_i`.  The conditions are:

* for a sign `e`, `x` in `1_mu U̇ 1_lam` and `y` in `1_{mu + e α i} U̇ 1_lam`,
  `(E_{e i} x, y) = q_i ^ (-1 - e ⟨h_i, mu⟩) (x, E_{-e i} y)`; that is,
  `(E_i x, y) = q_i ^ (-1 - ⟨h_i, mu⟩) (x, F_i y)` and
  `(F_i x, y) = q_i ^ (-1 + ⟨h_i, mu⟩) (x, E_i y)`;
* for words `w`, `w'` in the indices, `(E_w 1_lam, E_{w'} 1_lam) = (θ_w, θ_{w'})`, the value of
  Lusztig's form `LusztigFree.form` of the free algebra on the monomials
  `θ_w = θ_{i₁} ⋯ θ_{iₘ}`, where `E_w = E_{i₁} ⋯ E_{iₘ}`;
* `(x, y) = (y, x)`. -/
def IsLusztigForm (B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ) : Prop :=
  (∀ (e : ℤˣ) (i : I) (lam mu mu' : X) (hs : mu + wt α [(e, i)] = mu')
    (hs' : mu' + wt α [(-e, i)] = mu) (x : Hom C α h lam mu) (y : Hom C α h lam mu'),
    B lam mu' (comp C α h (RatFunc ℚ) indeterminate lam mu mu'
        (wordClass C α h mu mu' [(e, i)] hs) x) y =
      (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + (e : ℤ) * h i mu)) *
        B lam mu x (comp C α h (RatFunc ℚ) indeterminate lam mu' mu
          (wordClass C α h mu' mu [(-e, i)] hs') y)) ∧
  (∀ (lam mu : X) (w w' : List I)
    (hw : lam + wt α (w.map fun i => ((1 : ℤˣ), i)) = mu)
    (hw' : lam + wt α (w'.map fun i => ((1 : ℤˣ), i)) = mu),
    B lam mu (wordClass C α h lam mu (w.map fun i => ((1 : ℤˣ), i)) hw)
        (wordClass C α h lam mu (w'.map fun i => ((1 : ℤˣ), i)) hw') =
      LusztigFree.form C (LusztigFree.word w) (LusztigFree.word w')) ∧
  ∀ (lam mu : X) (x y : Hom C α h lam mu), B lam mu x y = B lam mu y x

/-- **Existence of Lusztig's form** on the idempotented quantum group (Lusztig, *Introduction to
quantum groups*, Theorem 26.1.2; Khovanov and Lauda, Proposition 2.2): when the simple coroots
and the simple roots pair to the Cartan matrix, `⟨h_i, α_j⟩ = a_ij`, a family of forms with the
properties `IsLusztigForm` exists, namely the pull-back `lusztigForm` of the product form of
`f ⊗ f` along `u ↦ u (1 ⊗ 1)`. -/
theorem exists_isLusztigForm (hα : ∀ i j, h i (α j) = C.cartan i j) :
    ∃ B : ∀ lam mu : X,
      Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ,
      IsLusztigForm C α h B :=
  ⟨lusztigForm C α h hα, (isLusztigFormCore_lusztigForm C α h hα).adjoint,
    (isLusztigFormCore_lusztigForm C α h hα).restrict_pos, lusztigForm_symm C α h hα⟩

open Classical in
/-- Lusztig's bilinear form `( , )` on the idempotented quantum group `U̇`, given by its
restrictions `form C α h lam mu` to the weight spaces `1_mu U̇ 1_lam`, for simple roots `α i` and
simple coroots `h i` that pair to the Cartan matrix, `⟨h_i, α_j⟩ = a_ij`: the family of
`ℚ(q)`-bilinear forms with the properties `IsLusztigForm`, that is, with `q_i = q ^ d i`,
`E_{1 i} = E_i` and `E_{-1 i} = F_i`,

* `(E_{e i} x, y) = q_i ^ (-1 - e ⟨h_i, mu⟩) (x, E_{-e i} y)` for a sign `e` and `x` of left
  weight `mu`;
* `(E_w 1_lam, E_{w'} 1_lam) = (θ_w, θ_{w'})`, the value of Lusztig's form of the algebra `f`,
  for words `w`, `w'` in the indices;
* `(x, y) = (y, x)`.

A family with these properties exists, by `exists_isLusztigForm`, and there is only one.  The
first property says `(u x, y) = (x, ρ̄(u) y)` for the generators `u = E_i`, `F_i`, where `ρ̄` is
the antiautomorphism with `ρ̄(E_i) = q_i⁻¹ K̃_{-i} F_i` and `ρ̄(F_i) = q_i⁻¹ K̃_i E_i`, which is
Lusztig's `ρ` at `v = q⁻¹`, as for `LusztigFree.form`.

See more: khovanov-lauda-iii p.9
See more: khovanov-lauda-iii p.8
See more: khovanov-lauda-iii p.15
Convention: the value is zero unless `⟨h_i, α_j⟩ = a_ij` for all `i`, `j`: only outside the source's root data, where `U̇` is zero; weight spaces are orthogonal by the type; the adjoint is `ρ̄ = ψρψ`, `ρ̄(1_μ E_{±i}) = q_i^(1 ∓ ⟨i,μ⟩) E_{∓i} 1_μ` (p. 15), Lusztig's `ρ` (26.1.1) at `v = q⁻¹`. -/
noncomputable def form (lam mu : X) :
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ :=
  if hα : ∀ i j, h i (α j) = C.cartan i j then
    Classical.choose (exists_isLusztigForm C α h hα) lam mu
  else 0

end Udot

end QuantumGroup
