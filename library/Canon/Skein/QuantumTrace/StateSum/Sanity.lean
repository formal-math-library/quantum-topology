import Canon.Lemmas.Skein.ChekhovFockRegular
import Canon.Lemmas.Skein.WeylOrdering
import Canon.Skein.QuantumTrace.StateSum.Widening.FurtherChecks

noncomputable section

namespace CombinatorialTriangulation.WeylOrderingTests

open LinearMap.BilinForm.QuantumTorus

variable (R : Type*) [CommRing R] (Δ : CombinatorialTriangulation) (ω : Rˣ)

/-- The empty monomial has Weyl ordering `1`. -/
theorem weylOrdering_nil : Δ.weylOrdering R ω [] = 1 := by
  rw [StateSumFurtherChecks.weylOrdering_eq_monomial]
  exact StateSumFurtherChecks.monomial_zero R

/-- A single power `Z_e^n` is its own Weyl ordering, with no scalar: the monomial of `n δ_e`. -/
theorem weylOrdering_singleton (e : Δ.Edge) (n : ℤ) :
    Δ.weylOrdering R ω [(e, n)] = monomial R ω Δ.weilPetersson (n • Pi.single e 1) := by
  rw [StateSumFurtherChecks.weylOrdering_eq_monomial]
  simp

/-- Two generators: `[Z_i Z_j] = ω^{-(δ_i, δ_j)} Z_i Z_j`, where `(δ_i, δ_j)` is the entry of the
form of the torus, so that `Z_i Z_j = ω^{2 (δ_i, δ_j)} Z_j Z_i`. -/
theorem weylOrdering_pair (i j : Δ.Edge) :
    Δ.weylOrdering R ω [(i, 1), (j, 1)] =
      algebraMap R _ ↑(ω ^ (-Δ.weilPetersson (Pi.single i 1) (Pi.single j 1))) *
        (monomial R ω Δ.weilPetersson (Pi.single i 1) *
          monomial R ω Δ.weilPetersson (Pi.single j 1)) := by
  rw [StateSumFurtherChecks.weylOrdering_eq_monomial, monomial_mul_monomial, ← mul_assoc, ← map_mul,
    ← Units.val_mul, ← zpow_add]
  simp

/-- The Weyl ordering of `Z_{i_1}^{n_1} ⋯ Z_{i_l}^{n_l}` is the monomial of the exponent vector
`∑ n_u δ_{i_u}`: the scalar cancels exactly the twists of the product. -/
theorem weylOrdering_eq_monomial (l : List (Δ.Edge × ℤ)) :
    Δ.weylOrdering R ω l =
      monomial R ω Δ.weilPetersson (l.map fun x => x.2 • Pi.single x.1 (1 : ℤ)).sum :=
  StateSumFurtherChecks.weylOrdering_eq_monomial R Δ ω l

/-- Reordering the factors does not change the Weyl ordering. -/
theorem weylOrdering_perm {l l' : List (Δ.Edge × ℤ)} (h : l.Perm l') :
    Δ.weylOrdering R ω l = Δ.weylOrdering R ω l' :=
  StateSumFurtherChecks.weylOrdering_perm R Δ ω h

/-- Agreement with `Skein.weylOrdering`, the Weyl ordering of abstract `ω`-commuting elements:
the factors are the powers `Z_{i_u}^{n_u}` and the exponents are `n_u n_v (δ_{i_u}, δ_{i_v})`. -/
theorem weylOrdering_eq_skein (l : List (Δ.Edge × ℤ)) :
    Δ.weylOrdering R ω l =
      Skein.weylOrdering ω
        (fun u v : Fin l.length => (l.get u).2 * (l.get v).2 *
          Δ.weilPetersson (Pi.single (l.get u).1 1) (Pi.single (l.get v).1 1))
        (fun u => monomial R ω Δ.weilPetersson ((l.get u).2 • Pi.single (l.get u).1 1)) := by
  have hsum : ∀ f : List (Δ.Edge × ℤ) → ℤ, f [] = 0 →
      (∀ x r, f (x :: r) = (r.map fun y =>
        x.2 * y.2 * Δ.weilPetersson (Pi.single x.1 1) (Pi.single y.1 1)).sum) →
      ∀ r, (r.tails.map f).sum = Skein.pairSum (fun x y : Δ.Edge × ℤ =>
        x.2 * y.2 * Δ.weilPetersson (Pi.single x.1 1) (Pi.single y.1 1)) r := by
    intro f h0 hf r
    induction r with
    | nil => simp [Skein.pairSum, h0]
    | cons x r ih => rw [List.tails_cons, List.map_cons, List.sum_cons, ih, Skein.pairSum_cons, hf]
  have hmap := Skein.weylWord_map ω (fun x y : Δ.Edge × ℤ =>
      x.2 * y.2 * Δ.weilPetersson (Pi.single x.1 1) (Pi.single y.1 1))
    (fun x : Δ.Edge × ℤ => monomial R ω Δ.weilPetersson (x.2 • Pi.single x.1 1)) l.get
    (List.finRange l.length)
  rw [List.map_get_finRange] at hmap
  rw [Skein.weylOrdering_eq_weylWord, show (fun u : Fin l.length =>
      monomial R ω Δ.weilPetersson ((l.get u).2 • Pi.single (l.get u).1 1)) =
      (fun x : Δ.Edge × ℤ => monomial R ω Δ.weilPetersson (x.2 • Pi.single x.1 1)) ∘ l.get from rfl,
    ← hmap, Skein.weylWord, Algebra.smul_def, weylOrdering, hsum _ rfl (fun _ _ => rfl) l]

/-- On the triangle with sides `0, 1, 2`, where `(δ_0, δ_1) = 1`: `[Z_0 Z_1] = ω⁻¹ Z_0 Z_1`. -/
theorem weylOrdering_triangle :
    oneTriangle.weylOrdering R ω [(0, 1), (1, 1)] =
      algebraMap R _ ↑ω⁻¹ * (monomial R ω oneTriangle.weilPetersson (Pi.single 0 1) *
        monomial R ω oneTriangle.weilPetersson (Pi.single 1 1)) := by
  rw [weylOrdering_pair,
    show oneTriangle.weilPetersson (Pi.single 0 1) (Pi.single 1 1) = 1 by decide, zpow_neg_one]

/-- In the other order the scalar is inverted: `[Z_1 Z_0] = ω Z_1 Z_0`. -/
theorem weylOrdering_triangle_swap :
    oneTriangle.weylOrdering R ω [(1, 1), (0, 1)] =
      algebraMap R _ ↑ω * (monomial R ω oneTriangle.weilPetersson (Pi.single 1 1) *
        monomial R ω oneTriangle.weilPetersson (Pi.single 0 1)) := by
  rw [weylOrdering_pair, show oneTriangle.weilPetersson (Pi.single 1 1) (Pi.single 0 1) = -1 by decide,
    neg_neg, zpow_one]

/-- The exponents enter the scalar: `[Z_0^2 Z_1^3] = ω^{-6} Z_0^2 Z_1^3` on the oneTriangle. -/
theorem weylOrdering_triangle_pow :
    oneTriangle.weylOrdering R ω [(0, 2), (1, 3)] =
      algebraMap R _ ↑(ω ^ (-6 : ℤ)) *
        (monomial R ω oneTriangle.weilPetersson ((2 : ℤ) • Pi.single 0 1) *
          monomial R ω oneTriangle.weilPetersson ((3 : ℤ) • Pi.single 1 1)) := by
  rw [StateSumFurtherChecks.weylOrdering_eq_monomial, monomial_mul_monomial, ← mul_assoc, ← map_mul,
    ← Units.val_mul, ← zpow_add]
  rw [show oneTriangle.weilPetersson ((2 : ℤ) • Pi.single 0 1) ((3 : ℤ) • Pi.single 1 1) = 6 by decide]
  simp

/-- The scalar depends on `ω`, not only on `ω²`: at `ω = -1` the torus is commutative, yet
`[Z_0 Z_1] = -Z_0 Z_1`. -/
theorem weylOrdering_triangle_neg_one :
    oneTriangle.weylOrdering R (-1) [(0, 1), (1, 1)] =
      algebraMap R _ (-1) * (monomial R (-1) oneTriangle.weilPetersson (Pi.single 0 1) *
        monomial R (-1) oneTriangle.weilPetersson (Pi.single 1 1)) := by
  rw [weylOrdering_triangle, inv_neg_one, Units.val_neg, Units.val_one]

/-- The Weyl ordering is not the plain product: over `ℚ` with `ω = 2`, `[Z_0 Z_1] ≠ Z_0 Z_1`. -/
theorem weylOrdering_triangle_ne_mul :
    oneTriangle.weylOrdering ℚ (Units.mk0 2 two_ne_zero) [(0, 1), (1, 1)] ≠
      monomial ℚ (Units.mk0 2 two_ne_zero) oneTriangle.weilPetersson (Pi.single 0 1) *
        monomial ℚ (Units.mk0 2 two_ne_zero) oneTriangle.weilPetersson (Pi.single 1 1) := by
  rw [weylOrdering_eq_monomial, monomial_mul_monomial,
    show oneTriangle.weilPetersson (Pi.single 0 1) (Pi.single 1 1) = 1 by decide, zpow_one,
    Units.val_mk0]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_smul, add_zero]
  intro h
  have h1 : algebraMap ℚ (LinearMap.BilinForm.QuantumTorus ℚ (Units.mk0 2 two_ne_zero)
      oneTriangle.weilPetersson) 1 * monomial ℚ (Units.mk0 2 two_ne_zero)
        oneTriangle.weilPetersson (Pi.single 0 1 + Pi.single 1 1) =
      algebraMap ℚ _ 2 * monomial ℚ (Units.mk0 2 two_ne_zero) oneTriangle.weilPetersson
        (Pi.single 0 1 + Pi.single 1 1) := by
    rw [map_one, one_mul]
    exact h
  have h2 := algebraMap_mul_monomial_injective _ h1
  norm_num at h2

end CombinatorialTriangulation.WeylOrderingTests

end
