import Canon.Topology.ThreeManifold.TuraevViro.Coloring.Sanity

noncomputable section
open Finset QuantumGroup TuraevViro
namespace TuraevViro.ColoringSanity

/-- Under the source's hypothesis `r ⩾ 3`, `IsAdmissibleTetrahedronColoring` is the source's
admissible coloring of a Euclidean tetrahedron (Definition 2.6, pdf p. 9): a colouring of the edges
by naturals is admissible exactly when every colour lies
in `I_r = {0, …, r − 2}` and, on each face, the three colours `(i, j, k)` satisfy
(1) `i + j ⩾ k`, `j + k ⩾ i`, `k + i ⩾ j`, (2) `i + j + k` even, (3) `i + j + k ⩽ 2(r − 2)`.
So the colours by all naturals take no value outside `I_r` on an admissible colouring, and the
level `r ⩾ 3` is a hypothesis here.
See more: detcherry-kalfagianni-yang-tv-volume, Definition 2.6.
Catalogue: qt-def-admissible-coloring-of-a-euclidean-tetrahedron. -/
theorem isAdmissibleTetrahedronColoring_iff (r : ℕ) (hr : 3 ≤ r) (c : TetrahedronEdge → ℕ) :
    IsAdmissibleTetrahedronColoring r c ↔ (∀ e, c e ≤ r - 2) ∧ ∀ a : Fin 4,
      let i := c (faceEdge a 0 1)
      let j := c (faceEdge a 1 2)
      let k := c (faceEdge a 0 2)
      k ≤ i + j ∧ i ≤ j + k ∧ j ≤ k + i ∧ Even (i + j + k) ∧ i + j + k ≤ 2 * (r - 2) := by
  have hmem : ∀ x, x ∈ levelColors r ↔ x ≤ r - 2 := fun x => by
    rw [levelColors, Finset.mem_range]
    omega
  have hcover : ∀ e : TetrahedronEdge, ∃ a : Fin 4,
      e = faceEdge a 0 1 ∨ e = faceEdge a 1 2 ∨ e = faceEdge a 0 2 := by
    decide
  constructor
  · intro h
    refine ⟨fun e => ?_, fun a => ?_⟩
    · obtain ⟨a, he | he | he⟩ := hcover e <;> subst he
      · exact (hmem _).1 (h a).1
      · exact (hmem _).1 (h a).2.1
      · exact (hmem _).1 (h a).2.2.1
    · obtain ⟨-, -, -, h₁, h₂, h₃, h₄, h₅⟩ := h a
      exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  · rintro ⟨hle, hf⟩ a
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hf a
    exact ⟨(hmem _).2 (hle _), (hmem _).2 (hle _), (hmem _).2 (hle _), h₁, h₂, h₃, h₄, h₅⟩

/-- Under the source's hypotheses (`r ⩾ 3`, `q` a `2r`-th root of unity with `q²` a primitive
`r`-th root, `c` an admissible colouring at level `r`), `TetrahedralGluing.tetrahedronWeight` is
the source's tetrahedron weight `|∆|_c` (pdf pp. 9–10): the
printed tetrahedral coefficient of the colours `c_ij = c(e_ij)` in the arrangement
`{c₁₂ c₁₃ c₂₃; c₃₄ c₂₄ c₁₄}` (vertex `v_i` is `i - 1`),
`(∏_{a ≤ 4} ∏_{b ≤ 3} [Q_b − T_a]!) / (∏ [c_ij]!)` ·
`∑_{z = max T}^{min Q} (−1)^z [z+1]! / (∏_a [z − T_a]! ∏_b [Q_b − z]!)`, where `[n]!` is the
product of the quotients `(q^s − q^{−s}) / (q − q^{−1})`, `s = 1, …, n`, and the half-sums
`T₁ = (c₁₂+c₁₃+c₂₃)/2`, `T₂ = (c₁₂+c₂₄+c₁₄)/2`, `T₃ = (c₁₃+c₃₄+c₁₄)/2`, `T₄ = (c₂₃+c₃₄+c₂₄)/2`,
`Q₁ = (c₁₂+c₁₃+c₃₄+c₂₄)/2`, `Q₂ = (c₁₂+c₂₃+c₃₄+c₁₄)/2`, `Q₃ = (c₁₃+c₂₃+c₂₄+c₁₄)/2` are taken
exactly, by their doubles (admissibility makes every such sum even). The condition
`q^{2r} = 1` and the admissibility are carried as printed; the proof uses only `q² ≠ 1`. The
quotients are Lean's total division; the differences are cut off at zero in `ℕ` (on an
admissible colouring every `Q_b − T_a` is at least zero by the triangle inequalities, and in
the sum `T_a ⩽ z ⩽ Q_b`, so no cut-off acts).
See more: detcherry-kalfagianni-yang-tv-volume, §2.2, unnumbered (following Definition 2.6).
Catalogue: qt-not-tetrahedron-weight-c-of-an-admissible-coloring. -/
theorem tetrahedronWeight_eq_printed {τ : Type} (g : TetrahedralGluing τ) (r : ℕ) (q : ℂˣ)
    (hr : 3 ≤ r) (_hq2r : (q : ℂ) ^ (2 * r) = 1) (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) r)
    (c : g.Edge → ℕ) (_hc : g.IsAdmissibleColoring r c) (t : τ) :
    let x := g.tetrahedronColoring c t
    let c₁₂ := x (tetrahedronEdge 0 1)
    let c₁₃ := x (tetrahedronEdge 0 2)
    let c₂₃ := x (tetrahedronEdge 1 2)
    let c₃₄ := x (tetrahedronEdge 2 3)
    let c₂₄ := x (tetrahedronEdge 1 3)
    let c₁₄ := x (tetrahedronEdge 0 3)
    let P : ℕ → ℂ := fun N => ∏ s ∈ range N,
      ((q : ℂ) ^ ((s : ℤ) + 1) - (q : ℂ) ^ (-((s : ℤ) + 1))) / ((q : ℂ) - (q : ℂ)⁻¹)
    ∀ T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ : ℕ, 2 * T₁ = c₁₂ + c₁₃ + c₂₃ → 2 * T₂ = c₁₂ + c₂₄ + c₁₄ →
      2 * T₃ = c₁₃ + c₃₄ + c₁₄ → 2 * T₄ = c₂₃ + c₃₄ + c₂₄ →
      2 * Q₁ = c₁₂ + c₁₃ + c₃₄ + c₂₄ → 2 * Q₂ = c₁₂ + c₂₃ + c₃₄ + c₁₄ →
      2 * Q₃ = c₁₃ + c₂₃ + c₂₄ + c₁₄ →
      let T : Fin 4 → ℕ := ![T₁, T₂, T₃, T₄]
      let Q : Fin 3 → ℕ := ![Q₁, Q₂, Q₃]
      g.tetrahedronWeight q c t =
        (∏ a, ∏ b, P (Q b - T a)) / (P c₁₂ * P c₁₃ * P c₂₃ * P c₃₄ * P c₂₄ * P c₁₄) *
          ∑ z ∈ Icc (max (max T₁ T₂) (max T₃ T₄)) (min Q₁ (min Q₂ Q₃)),
            (-1) ^ z * P (z + 1) / ((∏ a, P (z - T a)) * ∏ b, P (Q b - z)) := by
  intro x c₁₂ c₁₃ c₂₃ c₃₄ c₂₄ c₁₄ P T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ e₁ e₂ e₃ e₄ f₁ f₂ f₃ T Q
  have hx : (q : ℂ) ≠ 0 := q.ne_zero
  have hq1 : (q : ℂ) ^ 2 ≠ 1 := hq.ne_one (by omega)
  have h0 : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := by
    intro h
    apply hq1
    have h' : (q : ℂ) = (q : ℂ)⁻¹ := sub_eq_zero.1 h
    calc (q : ℂ) ^ 2 = (q : ℂ) * (q : ℂ)⁻¹ := by rw [sq]; nth_rewrite 2 [h']; rfl
      _ = 1 := mul_inv_cancel₀ hx
  have hnat : ∀ N : ℕ, ((q : ℂ) - (q : ℂ)⁻¹) * balancedInt q (N : ℤ) =
      (q : ℂ) ^ (N : ℤ) - (q : ℂ) ^ (-(N : ℤ)) := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [balancedInt]
    have hs : (N : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hN)
    simp only [balancedInt, hs, Int.natAbs_natCast, Int.cast_one, one_mul, mul_sum,
      Units.val_zpow_eq_zpow_val]
    have key : ∀ k ∈ range N, ((q : ℂ) - (q : ℂ)⁻¹) * (q : ℂ) ^ ((N : ℤ) - 1 - 2 * k) =
        (q : ℂ) ^ ((N : ℤ) - 2 * (k : ℕ)) - (q : ℂ) ^ ((N : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by
      intro k _
      have h1 := zpow_add_one₀ hx ((N : ℤ) - 1 - 2 * k)
      have h2 := zpow_sub_one₀ hx ((N : ℤ) - 1 - 2 * k)
      have e1 : (N : ℤ) - 1 - 2 * k + 1 = N - 2 * k := by ring
      have e2 : (N : ℤ) - 1 - 2 * k - 1 = N - 2 * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1] at h1
      rw [e2] at h2
      rw [h1, h2]
      ring
    rw [sum_congr rfl key, sum_range_sub' (fun i : ℕ => (q : ℂ) ^ ((N : ℤ) - 2 * (i : ℤ)))]
    have e3 : (N : ℤ) - 2 * (N : ℤ) = -(N : ℤ) := by ring
    simp only [Nat.cast_zero, mul_zero, sub_zero, e3]
  have hP : ∀ N, P N = balancedFactorial q N := by
    intro N
    simp only [P, balancedFactorial]
    refine prod_congr rfl fun s _ => ?_
    have h := hnat (s + 1)
    push_cast at h
    rw [div_eq_iff h0, mul_comm, h]
  have hT : racahFaceSum c₁₂ c₁₃ c₂₃ c₃₄ c₂₄ c₁₄ = T := by
    funext a
    fin_cases a <;> simp [racahFaceSum, T] <;> omega
  have hQ : racahQuadSum c₁₂ c₁₃ c₂₃ c₃₄ c₂₄ c₁₄ = Q := by
    funext b
    fin_cases b <;> simp [racahQuadSum, Q] <;> omega
  show tetrahedralCoefficient q c₁₂ c₁₃ c₂₃ c₃₄ c₂₄ c₁₄ = _
  simp only [tetrahedralCoefficient, sixJSymbol, racahSum, hT, hQ, hP]
  rfl

end TuraevViro.ColoringSanity
end
