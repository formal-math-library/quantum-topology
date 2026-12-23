import Canon.Topology.ThreeManifold.TuraevViro.Coloring

noncomputable section

namespace TuraevViro

open QuantumGroup

/-- A permutation `σ` of the vertices `0, 1, 2, 3` acting on the edges of the tetrahedron: the
edge `e_{kl}` goes to `e_{σ(k) σ(l)}`.
Catalogue: qt-not-tetrahedron-weight-c-of-an-admissible-coloring. -/
def permEdge (σ : Equiv.Perm (Fin 4)) (e : TetrahedronEdge) : TetrahedronEdge :=
  ⟨(e : Sym2 (Fin 4)).map σ, by
    rw [Sym2.isDiag_map σ.injective]
    exact e.2⟩

/-- The identity permutation fixes every edge.
Catalogue: qt-not-tetrahedron-weight-c-of-an-admissible-coloring. -/
theorem permEdge_one (e : TetrahedronEdge) : permEdge 1 e = e := by
  apply Subtype.ext
  simp only [permEdge, Equiv.Perm.coe_one, Sym2.map_id', id_eq]

/-- The product `σ * ρ` moves an edge as `ρ` does and then as `σ` does.
Catalogue: qt-not-tetrahedron-weight-c-of-an-admissible-coloring. -/
theorem permEdge_mul (σ ρ : Equiv.Perm (Fin 4)) (e : TetrahedronEdge) :
    permEdge (σ * ρ) e = permEdge σ (permEdge ρ e) := by
  apply Subtype.ext
  simp only [permEdge, Sym2.map_map]
  rfl

/-- The tetrahedral coefficient is unchanged when its six colours are re-arranged so that the
four face half-sums are permuted (by `α`), the three quadrilateral half-sums are permuted (by
`β`) and the product of the six colour factorials stays the same.
Catalogue: qt-not-tetrahedron-weight-c-of-an-admissible-coloring. -/
theorem tetrahedralCoefficient_eq_of_perm (q : ℂˣ) {i j k l m n i' j' k' l' m' n' : ℕ}
    (α : Equiv.Perm (Fin 4)) (β : Equiv.Perm (Fin 3))
    (hT : ∀ a, racahFaceSum i' j' k' l' m' n' a = racahFaceSum i j k l m n (α a))
    (hQ : ∀ b, racahQuadSum i' j' k' l' m' n' b = racahQuadSum i j k l m n (β b))
    (hF : balancedFactorial q i' * balancedFactorial q j' * balancedFactorial q k' *
        balancedFactorial q l' * balancedFactorial q m' * balancedFactorial q n' =
      balancedFactorial q i * balancedFactorial q j * balancedFactorial q k *
        balancedFactorial q l * balancedFactorial q m * balancedFactorial q n) :
    tetrahedralCoefficient q i' j' k' l' m' n' = tetrahedralCoefficient q i j k l m n := by
  have hle : ∀ (S : Fin 4 → ℕ) x, S x ≤ max (max (S 0) (S 1)) (max (S 2) (S 3)) := by
    intro S x
    fin_cases x <;> simp
  have hge : ∀ (S : Fin 3 → ℕ) x, min (S 0) (min (S 1) (S 2)) ≤ S x := by
    intro S x
    fin_cases x <;> simp
  have hmax : ∀ T : Fin 4 → ℕ, max (max (T (α 0)) (T (α 1))) (max (T (α 2)) (T (α 3))) =
      max (max (T 0) (T 1)) (max (T 2) (T 3)) := by
    intro T
    have h' : ∀ x, T x ≤ max (max (T (α 0)) (T (α 1))) (max (T (α 2)) (T (α 3))) := by
      intro x
      simpa using hle (fun y => T (α y)) (α.symm x)
    exact le_antisymm (max_le (max_le (hle T _) (hle T _)) (max_le (hle T _) (hle T _)))
      (max_le (max_le (h' _) (h' _)) (max_le (h' _) (h' _)))
  have hmin : ∀ Q : Fin 3 → ℕ, min (Q (β 0)) (min (Q (β 1)) (Q (β 2))) =
      min (Q 0) (min (Q 1) (Q 2)) := by
    intro Q
    have h' : ∀ x, min (Q (β 0)) (min (Q (β 1)) (Q (β 2))) ≤ Q x := by
      intro x
      simpa using hge (fun y => Q (β y)) (β.symm x)
    exact le_antisymm (le_min (h' _) (le_min (h' _) (h' _)))
      (le_min (hge Q _) (le_min (hge Q _) (hge Q _)))
  simp only [tetrahedralCoefficient, sixJSymbol, racahSum, hT, hQ, hF]
  generalize racahFaceSum i j k l m n = T
  generalize racahQuadSum i j k l m n = Q
  rw [hmax T, hmin Q]
  have hprod : ∏ a, ∏ b, balancedFactorial q (Q (β b) - T (α a)) =
      ∏ a, ∏ b, balancedFactorial q (Q b - T a) := by
    rw [Equiv.prod_comp α (fun a => ∏ b, balancedFactorial q (Q (β b) - T a))]
    exact Finset.prod_congr rfl fun a _ =>
      Equiv.prod_comp β (fun b => balancedFactorial q (Q b - T a))
  rw [hprod]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Equiv.prod_comp α (fun a => balancedFactorial q (z - T a)),
    Equiv.prod_comp β (fun b => balancedFactorial q (Q b - z))]

/-- Exchanging the vertices `0` and `1` of the tetrahedron moves the colours
`(c₁₂, c₁₃, c₂₃; c₃₄, c₂₄, c₁₄)` to `(c₁₂, c₂₃, c₁₃; c₃₄, c₁₄, c₂₄)`: the tetrahedral
coefficient is unchanged.
Catalogue: qt-not-tetrahedron-weight-c-of-an-admissible-coloring. -/
theorem tetrahedralCoefficient_swap_vertices_zero_one (q : ℂˣ) (i j k l m n : ℕ) :
    tetrahedralCoefficient q i k j l n m = tetrahedralCoefficient q i j k l m n :=
  tetrahedralCoefficient_eq_of_perm q (Equiv.swap 2 3) (Equiv.swap 0 1)
    (fun a => by fin_cases a <;> simp [racahFaceSum, Equiv.swap_apply_of_ne_of_ne] <;> omega)
    (fun b => by fin_cases b <;> simp [racahQuadSum, Equiv.swap_apply_of_ne_of_ne]; omega)
    (by ring)

/-- Exchanging the vertices `1` and `2` of the tetrahedron moves the colours
`(c₁₂, c₁₃, c₂₃; c₃₄, c₂₄, c₁₄)` to `(c₁₃, c₁₂, c₂₃; c₂₄, c₃₄, c₁₄)`: the tetrahedral
coefficient is unchanged.
Catalogue: qt-not-tetrahedron-weight-c-of-an-admissible-coloring. -/
theorem tetrahedralCoefficient_swap_vertices_one_two (q : ℂˣ) (i j k l m n : ℕ) :
    tetrahedralCoefficient q j i k m l n = tetrahedralCoefficient q i j k l m n :=
  tetrahedralCoefficient_eq_of_perm q (Equiv.swap 1 2) (Equiv.swap 1 2)
    (fun a => by fin_cases a <;> simp [racahFaceSum, Equiv.swap_apply_of_ne_of_ne] <;> omega)
    (fun b => by fin_cases b <;> simp [racahQuadSum, Equiv.swap_apply_of_ne_of_ne]; omega)
    (by ring)

/-- Exchanging the vertices `2` and `3` of the tetrahedron moves the colours
`(c₁₂, c₁₃, c₂₃; c₃₄, c₂₄, c₁₄)` to `(c₁₂, c₁₄, c₂₄; c₃₄, c₂₃, c₁₃)`: the tetrahedral
coefficient is unchanged.
Catalogue: qt-not-tetrahedron-weight-c-of-an-admissible-coloring. -/
theorem tetrahedralCoefficient_swap_vertices_two_three (q : ℂˣ) (i j k l m n : ℕ) :
    tetrahedralCoefficient q i n m l k j = tetrahedralCoefficient q i j k l m n :=
  tetrahedralCoefficient_eq_of_perm q (Equiv.swap 0 1) (Equiv.swap 0 1)
    (fun a => by fin_cases a <;> simp [racahFaceSum, Equiv.swap_apply_of_ne_of_ne] <;> omega)
    (fun b => by fin_cases b <;> simp [racahQuadSum, Equiv.swap_apply_of_ne_of_ne] <;> omega)
    (by ring)

/-- The generator `(0 1)`: precomposing an edge colouring `c'` with the transposition of the
vertices `0` and `1`, acting on edges, leaves the tetrahedral coefficient of its colours in the
slots `(c₁₂, c₁₃, c₂₃; c₃₄, c₂₄, c₁₄)` unchanged.
Catalogue: qt-not-tetrahedron-weight-c-of-an-admissible-coloring. -/
theorem tetrahedralCoefficient_comp_permEdge_swap_zero_one (q : ℂˣ)
    (c' : TetrahedronEdge → ℕ) :
    tetrahedralCoefficient q
      ((c' ∘ permEdge (Equiv.swap 0 1)) (tetrahedronEdge 0 1))
      ((c' ∘ permEdge (Equiv.swap 0 1)) (tetrahedronEdge 0 2))
      ((c' ∘ permEdge (Equiv.swap 0 1)) (tetrahedronEdge 1 2))
      ((c' ∘ permEdge (Equiv.swap 0 1)) (tetrahedronEdge 2 3))
      ((c' ∘ permEdge (Equiv.swap 0 1)) (tetrahedronEdge 1 3))
      ((c' ∘ permEdge (Equiv.swap 0 1)) (tetrahedronEdge 0 3)) =
    tetrahedralCoefficient q (c' (tetrahedronEdge 0 1)) (c' (tetrahedronEdge 0 2))
      (c' (tetrahedronEdge 1 2)) (c' (tetrahedronEdge 2 3)) (c' (tetrahedronEdge 1 3))
      (c' (tetrahedronEdge 0 3)) := by
  have h₁ : permEdge (Equiv.swap 0 1) (tetrahedronEdge 0 1) = tetrahedronEdge 0 1 := by decide
  have h₂ : permEdge (Equiv.swap 0 1) (tetrahedronEdge 0 2) = tetrahedronEdge 1 2 := by decide
  have h₃ : permEdge (Equiv.swap 0 1) (tetrahedronEdge 1 2) = tetrahedronEdge 0 2 := by decide
  have h₄ : permEdge (Equiv.swap 0 1) (tetrahedronEdge 2 3) = tetrahedronEdge 2 3 := by decide
  have h₅ : permEdge (Equiv.swap 0 1) (tetrahedronEdge 1 3) = tetrahedronEdge 0 3 := by decide
  have h₆ : permEdge (Equiv.swap 0 1) (tetrahedronEdge 0 3) = tetrahedronEdge 1 3 := by decide
  simp only [Function.comp_apply, h₁, h₂, h₃, h₄, h₅, h₆]
  exact tetrahedralCoefficient_swap_vertices_zero_one q _ _ _ _ _ _

/-- The generator `(1 2)`: precomposing an edge colouring `c'` with the transposition of the
vertices `1` and `2`, acting on edges, leaves the tetrahedral coefficient of its colours in the
slots `(c₁₂, c₁₃, c₂₃; c₃₄, c₂₄, c₁₄)` unchanged.
Catalogue: qt-not-tetrahedron-weight-c-of-an-admissible-coloring. -/
theorem tetrahedralCoefficient_comp_permEdge_swap_one_two (q : ℂˣ)
    (c' : TetrahedronEdge → ℕ) :
    tetrahedralCoefficient q
      ((c' ∘ permEdge (Equiv.swap 1 2)) (tetrahedronEdge 0 1))
      ((c' ∘ permEdge (Equiv.swap 1 2)) (tetrahedronEdge 0 2))
      ((c' ∘ permEdge (Equiv.swap 1 2)) (tetrahedronEdge 1 2))
      ((c' ∘ permEdge (Equiv.swap 1 2)) (tetrahedronEdge 2 3))
      ((c' ∘ permEdge (Equiv.swap 1 2)) (tetrahedronEdge 1 3))
      ((c' ∘ permEdge (Equiv.swap 1 2)) (tetrahedronEdge 0 3)) =
    tetrahedralCoefficient q (c' (tetrahedronEdge 0 1)) (c' (tetrahedronEdge 0 2))
      (c' (tetrahedronEdge 1 2)) (c' (tetrahedronEdge 2 3)) (c' (tetrahedronEdge 1 3))
      (c' (tetrahedronEdge 0 3)) := by
  have h₁ : permEdge (Equiv.swap 1 2) (tetrahedronEdge 0 1) = tetrahedronEdge 0 2 := by decide
  have h₂ : permEdge (Equiv.swap 1 2) (tetrahedronEdge 0 2) = tetrahedronEdge 0 1 := by decide
  have h₃ : permEdge (Equiv.swap 1 2) (tetrahedronEdge 1 2) = tetrahedronEdge 1 2 := by decide
  have h₄ : permEdge (Equiv.swap 1 2) (tetrahedronEdge 2 3) = tetrahedronEdge 1 3 := by decide
  have h₅ : permEdge (Equiv.swap 1 2) (tetrahedronEdge 1 3) = tetrahedronEdge 2 3 := by decide
  have h₆ : permEdge (Equiv.swap 1 2) (tetrahedronEdge 0 3) = tetrahedronEdge 0 3 := by decide
  simp only [Function.comp_apply, h₁, h₂, h₃, h₄, h₅, h₆]
  exact tetrahedralCoefficient_swap_vertices_one_two q _ _ _ _ _ _

/-- The generator `(2 3)`: precomposing an edge colouring `c'` with the transposition of the
vertices `2` and `3`, acting on edges, leaves the tetrahedral coefficient of its colours in the
slots `(c₁₂, c₁₃, c₂₃; c₃₄, c₂₄, c₁₄)` unchanged.
Catalogue: qt-not-tetrahedron-weight-c-of-an-admissible-coloring. -/
theorem tetrahedralCoefficient_comp_permEdge_swap_two_three (q : ℂˣ)
    (c' : TetrahedronEdge → ℕ) :
    tetrahedralCoefficient q
      ((c' ∘ permEdge (Equiv.swap 2 3)) (tetrahedronEdge 0 1))
      ((c' ∘ permEdge (Equiv.swap 2 3)) (tetrahedronEdge 0 2))
      ((c' ∘ permEdge (Equiv.swap 2 3)) (tetrahedronEdge 1 2))
      ((c' ∘ permEdge (Equiv.swap 2 3)) (tetrahedronEdge 2 3))
      ((c' ∘ permEdge (Equiv.swap 2 3)) (tetrahedronEdge 1 3))
      ((c' ∘ permEdge (Equiv.swap 2 3)) (tetrahedronEdge 0 3)) =
    tetrahedralCoefficient q (c' (tetrahedronEdge 0 1)) (c' (tetrahedronEdge 0 2))
      (c' (tetrahedronEdge 1 2)) (c' (tetrahedronEdge 2 3)) (c' (tetrahedronEdge 1 3))
      (c' (tetrahedronEdge 0 3)) := by
  have h₁ : permEdge (Equiv.swap 2 3) (tetrahedronEdge 0 1) = tetrahedronEdge 0 1 := by decide
  have h₂ : permEdge (Equiv.swap 2 3) (tetrahedronEdge 0 2) = tetrahedronEdge 0 3 := by decide
  have h₃ : permEdge (Equiv.swap 2 3) (tetrahedronEdge 1 2) = tetrahedronEdge 1 3 := by decide
  have h₄ : permEdge (Equiv.swap 2 3) (tetrahedronEdge 2 3) = tetrahedronEdge 2 3 := by decide
  have h₅ : permEdge (Equiv.swap 2 3) (tetrahedronEdge 1 3) = tetrahedronEdge 1 2 := by decide
  have h₆ : permEdge (Equiv.swap 2 3) (tetrahedronEdge 0 3) = tetrahedronEdge 0 2 := by decide
  simp only [Function.comp_apply, h₁, h₂, h₃, h₄, h₅, h₆]
  exact tetrahedralCoefficient_swap_vertices_two_three q _ _ _ _ _ _

/-- The tetrahedral coefficient is invariant under the permutations of the vertices: for every
edge colouring `c'` of a tetrahedron and every `σ : Equiv.Perm (Fin 4)` acting on edges, the
coefficient of the colours of `c' ∘ permEdge σ` in the slots `(c₁₂, c₁₃, c₂₃; c₃₄, c₂₄, c₁₄)`
equals that of `c'`. It follows from the three generators `(0 1)`, `(1 2)`, `(2 3)`.
Catalogue: qt-not-tetrahedron-weight-c-of-an-admissible-coloring. -/
theorem tetrahedralCoefficient_comp_permEdge (q : ℂˣ) (c' : TetrahedronEdge → ℕ)
    (σ : Equiv.Perm (Fin 4)) :
    tetrahedralCoefficient q
      ((c' ∘ permEdge σ) (tetrahedronEdge 0 1)) ((c' ∘ permEdge σ) (tetrahedronEdge 0 2))
      ((c' ∘ permEdge σ) (tetrahedronEdge 1 2)) ((c' ∘ permEdge σ) (tetrahedronEdge 2 3))
      ((c' ∘ permEdge σ) (tetrahedronEdge 1 3)) ((c' ∘ permEdge σ) (tetrahedronEdge 0 3)) =
    tetrahedralCoefficient q (c' (tetrahedronEdge 0 1)) (c' (tetrahedronEdge 0 2))
      (c' (tetrahedronEdge 1 2)) (c' (tetrahedronEdge 2 3)) (c' (tetrahedronEdge 1 3))
      (c' (tetrahedronEdge 0 3)) := by
  have hgen : ∀ i : Fin 3, Equiv.swap i.castSucc i.succ = Equiv.swap 0 1 ∨
      Equiv.swap i.castSucc i.succ = Equiv.swap 1 2 ∨
        Equiv.swap i.castSucc i.succ = Equiv.swap 2 3 := by
    decide
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top σ
  induction hσ using Submonoid.closure_induction generalizing c' with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rcases hgen i with h | h | h <;> simp only [h]
    · exact tetrahedralCoefficient_comp_permEdge_swap_zero_one q c'
    · exact tetrahedralCoefficient_comp_permEdge_swap_one_two q c'
    · exact tetrahedralCoefficient_comp_permEdge_swap_two_three q c'
  | one => simp only [Function.comp_apply, permEdge_one]
  | mul x y _ _ hx hy =>
    have hc : c' ∘ permEdge (x * y) = (c' ∘ permEdge x) ∘ permEdge y := by
      funext e
      simp only [Function.comp_apply, permEdge_mul]
    rw [hc, hy (c' ∘ permEdge x), hx c']

/-- The tetrahedral coefficient of an admissible colouring is invariant under the permutations
of the vertices: if `c'` is admissible at level `r`, then for every `σ : Equiv.Perm (Fin 4)`
acting on edges the coefficient of the colours of `c' ∘ permEdge σ` in the slots
`(c₁₂, c₁₃, c₂₃; c₃₄, c₂₄, c₁₄)` equals that of `c'`.
Catalogue: qt-not-tetrahedron-weight-c-of-an-admissible-coloring. -/
theorem tetrahedralCoefficient_comp_permEdge_of_isAdmissible (q : ℂˣ) (r : ℕ)
    (c' : TetrahedronEdge → ℕ) (_hc : IsAdmissibleTetrahedronColoring r c')
    (σ : Equiv.Perm (Fin 4)) :
    tetrahedralCoefficient q
      ((c' ∘ permEdge σ) (tetrahedronEdge 0 1)) ((c' ∘ permEdge σ) (tetrahedronEdge 0 2))
      ((c' ∘ permEdge σ) (tetrahedronEdge 1 2)) ((c' ∘ permEdge σ) (tetrahedronEdge 2 3))
      ((c' ∘ permEdge σ) (tetrahedronEdge 1 3)) ((c' ∘ permEdge σ) (tetrahedronEdge 0 3)) =
    tetrahedralCoefficient q (c' (tetrahedronEdge 0 1)) (c' (tetrahedronEdge 0 2))
      (c' (tetrahedronEdge 1 2)) (c' (tetrahedronEdge 2 3)) (c' (tetrahedronEdge 1 3))
      (c' (tetrahedronEdge 0 3)) :=
  tetrahedralCoefficient_comp_permEdge q c' σ

/-- At every level `r ≥ 5` the triples `(2, 2, 2)` and `(2, 1, 1)` are admissible and
`(2, 2, 1)` is not (its sum `5` is odd): admissibility is a condition on each face triple.
Catalogue: qt-not-tetrahedron-weight-c-of-an-admissible-coloring. -/
theorem isAdmissibleColorTriple_two_two_two_two_one_one_not_two_two_one (r : ℕ) (hr : 5 ≤ r) :
    IsAdmissibleColorTriple r 2 2 2 ∧ IsAdmissibleColorTriple r 2 1 1 ∧
      ¬IsAdmissibleColorTriple r 2 2 1 := by
  refine ⟨⟨?_, ?_, ?_, by omega, by omega, by omega, ⟨3, rfl⟩, by omega⟩,
    ⟨?_, ?_, ?_, by omega, by omega, by omega, ⟨2, rfl⟩, by omega⟩, ?_⟩
  all_goals try (simp only [levelColors, Finset.mem_range]; omega)
  rintro ⟨-, -, -, -, -, -, he, -⟩
  exact absurd he (by decide)

end TuraevViro
