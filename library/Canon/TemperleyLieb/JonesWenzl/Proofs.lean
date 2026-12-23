/-
Proofs of the statements on Jones–Wenzl idempotents.
-/
import Canon.TemperleyLieb.JonesWenzl.Statements
import Canon.Lemmas.TemperleyLieb.JonesWenzl

namespace TemperleyLiebB

universe u

/-- Route: the published proof is by induction on Wenzl's recursion (idempotency and the
vanishing of the products with the generators: `jonesWenzl_idempotent_and_annihilated`, from
`TL.wenzl_idempotent_and_annihilated` and `WenzlRecursion.idempotent_and_annihilated`), followed
by the observation that an element killed by the generators is killed by every basis diagram
with a cup or a cap (`TL.mul_basis_eq_zero_of_mul_gen`, `TL.basis_mul_eq_zero_of_gen_mul`) and
hence absorbs products (`TL.clasp_mul`, `TL.mul_clasp`). The coefficient at the identity diagram
is read off from the recursion (`eps_jonesWenzl`). Departure: the loop value is any element of a
commutative ring for which the Chebyshev values `Δ 0, …, Δ (n - 1)` are invertible, and `n = 0`
is allowed. -/
theorem jonesWenzl_absorbing_proved {k : Type u} [CommRing k] (δ : k) (n : ℕ)
    (hΔ : ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    TL.eps k δ n (jonesWenzl k δ n) = 1 ∧
      (∀ x : TL k δ n, jonesWenzl k δ n * x = TL.eps k δ n x • jonesWenzl k δ n ∧
        x * jonesWenzl k δ n = TL.eps k δ n x • jonesWenzl k δ n) ∧
      (∀ D : Diagram n n, TL.basis k δ n D ≠ 1 →
        jonesWenzl k δ n * TL.basis k δ n D = 0 ∧ TL.basis k δ n D * jonesWenzl k δ n = 0) ∧
      jonesWenzl k δ n * jonesWenzl k δ n = jonesWenzl k δ n :=
  ⟨eps_jonesWenzl δ n, fun x => ⟨jonesWenzl_mul hΔ x, mul_jonesWenzl hΔ x⟩,
    fun _ hD => ⟨jonesWenzl_mul_basis hΔ (TL.ne_id_of_basis_ne_one hD),
      basis_mul_jonesWenzl hΔ (TL.ne_id_of_basis_ne_one hD)⟩,
    jonesWenzl_mul_self hΔ⟩

/-- Route: Kuperberg's argument. Right multiplication by the clasp and the map
`x ↦ ε(x) P` agree on the diagram basis (`TL.clasp_mul`, from `Absorbing.mul_eq_coord_smul`); the
reflection of the clasp is a left-handed clasp, and a right-handed and a left-handed clasp are
equal (`Absorbing.eq_of_right_of_left`), which gives uniqueness (`IsInternalClasp.eq`, from
`TL.clasp_unique`), and the annihilation from the left (`TL.basis_mul_clasp`). Departure: the
statement that the clasp is a Jones–Wenzl idempotent
(`isInternalClasp_iff_isJonesWenzlIdempotent`) uses that every basis diagram other than the
identity is a multiple of a generator over any ring (`TL.exists_gen_mul_eq_basis`). -/
theorem isInternalClasp_absorbing_unique_proved {k : Type u} [CommRing k] (δ : k) (n : ℕ)
    (P : TL k δ n) (hP : IsInternalClasp P) :
    (∀ x : TL k δ n, P * x = TL.eps k δ n x • P) ∧
      ((∀ D : Diagram n n, TL.basis k δ n D ≠ 1 → TL.basis k δ n D * P = 0) ∧
        ∀ x : TL k δ n, x * P = TL.eps k δ n x • P) ∧
      ((∀ P' : TL k δ n, IsInternalClasp P' → P' = P) ∧ IsJonesWenzlIdempotent P) ∧
      P * P = P := by
  have hε := hP.1
  have hkill : ∀ D, D ≠ Diagram.id n → P * TL.basis k δ n D = 0 := fun D hD => hP.mul_basis hD
  have hleft : ∀ D, D ≠ Diagram.id n → TL.basis k δ n D * P = 0 :=
    fun D hD => TL.basis_mul_clasp hε hkill hD
  exact ⟨TL.clasp_mul hkill, ⟨fun D hD => hleft D (TL.ne_id_of_basis_ne_one hD),
    TL.mul_clasp hleft⟩, ⟨fun P' hP' => hP.eq hP',
      (isInternalClasp_iff_isJonesWenzlIdempotent P).1 hP⟩,
    TL.clasp_idempotent hε hkill⟩

/-- Route: existence is Wenzl's recursion (`isJonesWenzlIdempotent_jonesWenzl`): its denominators
are the values `S j (2 cos (π / m))` `= sin ((j + 1) π / m) / sin (π / m)`, which do not vanish
for `j + 1 < m` (`ChebyshevValues.isUnit_eval_S_complex`). Uniqueness: an idempotent of this kind
is a clasp (`isInternalClasp_iff_isJonesWenzlIdempotent`) and clasps are unique
(`IsInternalClasp.eq`). -/
theorem existsUnique_isJonesWenzlIdempotent_proved (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hn : n < m) :
    ∃! f : TL ℂ ((2 * Real.cos (Real.pi / m) : ℝ) : ℂ) n, IsJonesWenzlIdempotent f := by
  have _ := hm
  have hΔ : ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S ℂ j).eval
      (((2 * Real.cos (Real.pi / m) : ℝ)) : ℂ)) :=
    fun j hj => ChebyshevValues.isUnit_eval_S_complex m j (by omega)
  refine ⟨jonesWenzl ℂ _ n, isJonesWenzlIdempotent_jonesWenzl hΔ, fun g hg => ?_⟩
  exact (isInternalClasp_jonesWenzl hΔ).eq
    ((isInternalClasp_iff_isJonesWenzlIdempotent g).2 hg)

end TemperleyLiebB
