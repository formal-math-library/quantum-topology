import Canon.Skein.Teichmuller.Quantum.ChekhovFock

noncomputable section

namespace ChekhovFockFurtherChecks2

open CombinatorialTriangulation

variable (Δ : CombinatorialTriangulation)

/-- Two sides `(f, i) ≠ (g, j)` carrying one edge glue the corners crosswise: `v_i` of `f` is
`v_{j+1}` of `g`, and `v_{i+1}` of `f` is `v_j` of `g`.
See more: bonahon-wong-representations-III, §3.3, unnumbered.
Catalogue: qt-def-central-element-h-v-associated-to-a-vertex-of-the-triangulat. -/
theorem vertex_eq_of_side_eq {f g : Δ.Face} {i j : Fin 3} (hne : (f, i) ≠ (g, j))
    (hs : Δ.side f i = Δ.side g j) :
    Δ.vertex (f, i) = Δ.vertex (g, j + 1) ∧ Δ.vertex (f, i + 1) = Δ.vertex (g, j) :=
  ⟨Quot.sound ⟨f, g, i, j, hne, hs, rfl, rfl⟩,
    (Quot.sound ⟨g, f, j, i, Ne.symm hne, hs.symm, rfl, rfl⟩ :
      Δ.vertex (g, j) = Δ.vertex (f, i + 1)).symm⟩

open Classical in
/-- `k_e` read off one side: for any side `p = (f, i)` carrying `e`, `endpointCount v e` is the
number of the ends `v_i, v_{i+1}` of that side equal to `v`.
See more: bonahon-wong-representations-III, §3.3, unnumbered.
Catalogue: qt-def-central-element-h-v-associated-to-a-vertex-of-the-triangulat. -/
theorem endpointCount_eq_of_side (v : Δ.Vertex) (p : Δ.Face × Fin 3) :
    Δ.endpointCount v (Δ.side p.1 p.2) =
      (if Δ.vertex p = v then 1 else 0) + if Δ.vertex (p.1, p.2 + 1) = v then 1 else 0 := by
  set s := Finset.univ.filter fun p' : Δ.Face × Fin 3 => Δ.side p'.1 p'.2 = Δ.side p.1 p.2
  have hp : p ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have hconst : ∀ p' ∈ s, ((if Δ.vertex p' = v then 1 else 0) +
      if Δ.vertex (p'.1, p'.2 + 1) = v then 1 else 0) =
      (if Δ.vertex p = v then 1 else 0) + if Δ.vertex (p.1, p.2 + 1) = v then 1 else 0 := by
    intro p' hp'
    by_cases h : p' = p
    · rw [h]
    · have hs : Δ.side p.1 p.2 = Δ.side p'.1 p'.2 := ((Finset.mem_filter.1 hp').2).symm
      obtain ⟨h₁, h₂⟩ := vertex_eq_of_side_eq Δ (f := p.1) (g := p'.1) (i := p.2) (j := p'.2)
        (fun h' => h (Prod.ext (congrArg Prod.fst h').symm (congrArg Prod.snd h').symm)) hs
      rw [← h₂, ← h₁, add_comm]
  unfold CombinatorialTriangulation.endpointCount
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_div_cancel_left _ (Finset.card_pos.2 ⟨p, hp⟩)

/-- `k_e ∈ {0, 1, 2}`: `endpointCount v e` takes the values `0`, `1`, `2` only.
See more: bonahon-wong-representations-III, §3.3, unnumbered.
Catalogue: qt-def-central-element-h-v-associated-to-a-vertex-of-the-triangulat. -/
theorem endpointCount_mem (v : Δ.Vertex) (e : Δ.Edge) :
    Δ.endpointCount v e ∈ ({0, 1, 2} : Finset ℕ) := by
  have hne : Nonempty {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} := by
    have h := Δ.card_side e
    rw [Nat.card_eq_fintype_card] at h
    exact Fintype.card_pos_iff.1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega)
  obtain ⟨⟨p, rfl⟩⟩ := hne
  rw [endpointCount_eq_of_side]
  split_ifs <;> decide

/-- `Σ_v k_e = 2`: the two ends of every edge, counted over all vertices of `Δ` (a finite sum;
no `Fintype` instance on `Δ.Vertex` is assumed).
See more: bonahon-wong-representations-III, §3.3, unnumbered.
Catalogue: qt-def-central-element-h-v-associated-to-a-vertex-of-the-triangulat. -/
theorem finsum_endpointCount (e : Δ.Edge) : ∑ᶠ v : Δ.Vertex, Δ.endpointCount v e = 2 := by
  classical
  have hne : Nonempty {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} := by
    have h := Δ.card_side e
    rw [Nat.card_eq_fintype_card] at h
    exact Fintype.card_pos_iff.1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega)
  obtain ⟨⟨p, rfl⟩⟩ := hne
  let _ : Fintype Δ.Vertex := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  simp only [endpointCount_eq_of_side]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Nat.reduceAdd]

end ChekhovFockFurtherChecks2
