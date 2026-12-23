import Canon.Skein.Teichmuller.Quantum.ChekhovFock

noncomputable section

namespace ChekhovFockFurtherChecks

open CombinatorialTriangulation LinearMap.BilinForm.QuantumTorus PuncturedSurface

section Vertex

variable (Δ : CombinatorialTriangulation)

/-- Module `Canon.Skein.Teichmuller.Quantum.ChekhovFock`: when the sides `(f, i) ≠ (g, j)` carry
one edge, the corners are glued crosswise: `v_i` of `f` is `v_{j+1}` of `g` and `v_{i+1}` of `f`
is `v_j` of `g`.
Catalogue: qt-def-central-element-h-v-associated-to-a-vertex-of-the-triangulat. -/
theorem vertex_glue {f g : Δ.Face} {i j : Fin 3} (hne : (f, i) ≠ (g, j))
    (hs : Δ.side f i = Δ.side g j) :
    Δ.vertex (f, i) = Δ.vertex (g, j + 1) ∧ Δ.vertex (f, i + 1) = Δ.vertex (g, j) :=
  ⟨Quot.sound ⟨f, g, i, j, hne, hs, rfl, rfl⟩,
    (Quot.sound ⟨g, f, j, i, Ne.symm hne, hs.symm, rfl, rfl⟩ : Δ.vertex (g, j) = _).symm⟩

/-- Module `Canon.Skein.Teichmuller.Quantum.ChekhovFock`: every edge is carried by some side of
some face.
Catalogue: qt-def-central-element-h-v-associated-to-a-vertex-of-the-triangulat. -/
theorem exists_side (e : Δ.Edge) : ∃ p : Δ.Face × Fin 3, Δ.side p.1 p.2 = e := by
  have h := Δ.card_side e
  have h0 : Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} ≠ 0 := by
    intro h0
    rw [h0] at h
    simp at h
  obtain ⟨⟨p, hp⟩⟩ := (Nat.card_ne_zero.1 h0).1
  exact ⟨p, hp⟩

open Classical in
/-- Module `Canon.Skein.Teichmuller.Quantum.ChekhovFock`: for any side `(f, i)` carrying `e`,
`k_e = [v_i = v] + [v_{i+1} = v]`, the number of the two ends of that side at `v`.
Catalogue: qt-def-central-element-h-v-associated-to-a-vertex-of-the-triangulat. -/
theorem endpointCount_eq {v : Δ.Vertex} {e : Δ.Edge} {f : Δ.Face} {i : Fin 3}
    (h : Δ.side f i = e) :
    Δ.endpointCount v e =
      (if Δ.vertex (f, i) = v then 1 else 0) + if Δ.vertex (f, i + 1) = v then 1 else 0 := by
  have key : ∀ p ∈ Finset.univ.filter (fun p : Δ.Face × Fin 3 => Δ.side p.1 p.2 = e),
      ((if Δ.vertex p = v then 1 else 0) + if Δ.vertex (p.1, p.2 + 1) = v then 1 else 0) =
        (if Δ.vertex (f, i) = v then 1 else 0) + if Δ.vertex (f, i + 1) = v then 1 else 0 := by
    rintro ⟨g, j⟩ hp
    rw [Finset.mem_filter] at hp
    by_cases hpe : (g, j) = (f, i)
    · rw [hpe]
    · obtain ⟨h₁, h₂⟩ := vertex_glue Δ hpe (hp.2.trans h.symm)
      simp only [h₁, h₂]
      exact Nat.add_comm _ _
  have hcard : 0 < (Finset.univ.filter fun p : Δ.Face × Fin 3 => Δ.side p.1 p.2 = e).card :=
    Finset.card_pos.2 ⟨(f, i), by simp [h]⟩
  unfold CombinatorialTriangulation.endpointCount
  rw [Finset.sum_congr rfl key, Finset.sum_const, smul_eq_mul, Nat.mul_div_cancel_left _ hcard]

/-- Module `Canon.Skein.Teichmuller.Quantum.ChekhovFock`: `k_e ∈ {0, 1, 2}`, i.e. `k_e ≤ 2`.
Catalogue: qt-def-central-element-h-v-associated-to-a-vertex-of-the-triangulat. -/
theorem endpointCount_le_two (v : Δ.Vertex) (e : Δ.Edge) : Δ.endpointCount v e ≤ 2 := by
  classical
  obtain ⟨⟨f, i⟩, hp⟩ := exists_side Δ e
  rw [endpointCount_eq Δ hp]
  split_ifs <;> omega

/-- Module `Canon.Skein.Teichmuller.Quantum.ChekhovFock`: summed over all vertices, the counts
of an edge are `Σ_v k_e = 2`: the edge has two ends.
Catalogue: qt-def-central-element-h-v-associated-to-a-vertex-of-the-triangulat. -/
theorem sum_endpointCount [Fintype Δ.Vertex] (e : Δ.Edge) : ∑ v, Δ.endpointCount v e = 2 := by
  classical
  obtain ⟨⟨f, i⟩, hp⟩ := exists_side Δ e
  simp only [endpointCount_eq Δ hp, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

/-- Module `Canon.Skein.Teichmuller.Quantum.ChekhovFock`: the exponent vector `k_v` of `H_v` is
balanced, `k_v ∈ K_Δ`, so `H_v` lies in `Z^ω_λ`.
Catalogue: qt-def-central-element-h-v-associated-to-a-vertex-of-the-triangulat. -/
theorem endpointCount_mem_balancedMaps (v : Δ.Vertex) :
    (fun e => (Δ.endpointCount v e : ℤ)) ∈ Δ.balancedMaps := by
  classical
  have key : ∀ a b c : ℕ, Even (((a + b : ℕ) : ℤ) + ((b + c : ℕ) : ℤ) + ((c + a : ℕ) : ℤ)) :=
    fun a b c => ⟨a + b + c, by push_cast; ring⟩
  intro T
  have h0 := endpointCount_eq Δ (v := v) (rfl : Δ.side T 0 = _)
  have h1 := endpointCount_eq Δ (v := v) (rfl : Δ.side T 1 = _)
  have h2 := endpointCount_eq Δ (v := v) (rfl : Δ.side T 2 = _)
  simp only [h0, h1, h2]
  exact key _ _ _

end Vertex

section Product

variable {E R : Type*} [AddCommGroup E] [CommRing R] (ω : Rˣ) (B : LinearMap.BilinForm ℤ E)

/-- Module `Canon.Skein.Teichmuller.Quantum.ChekhovFock`: the defining relation
`Z_a Z_b = ω^{B(a, b)} Z_{a+b}` of the quantum torus.
Catalogue: qt-def-central-element-h-v-associated-to-a-vertex-of-the-triangulat. -/
theorem monomial_mul_monomial (a b : E) :
    monomial R ω B a * monomial R ω B b = (↑(ω ^ B a b) : R) • monomial R ω B (a + b) := by
  rw [Algebra.smul_def, monomial, monomial, monomial, ← map_mul,
    ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

/-- Module `Canon.Skein.Teichmuller.Quantum.ChekhovFock`: the relation `Z_0 = 1` of the quantum
torus.
Catalogue: qt-def-central-element-h-v-associated-to-a-vertex-of-the-triangulat. -/
theorem monomial_zero_eq_one : monomial R ω B 0 = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

/-- Module `Canon.Skein.Teichmuller.Quantum.ChekhovFock`: an ordered product of monomials is
`Z_{a_1} ⋯ Z_{a_n} = ω^{Σ_{i<j} B(a_i, a_j)} Z_{a_1 + ⋯ + a_n}`, by induction from the defining
relation.
Catalogue: qt-def-central-element-h-v-associated-to-a-vertex-of-the-triangulat. -/
theorem prod_ofFn_monomial : ∀ {n : ℕ} (a : Fin n → E),
    (List.ofFn fun i => monomial R ω B (a i)).prod =
      (↑(ω ^ ∑ i, ∑ j, if i < j then B (a i) (a j) else 0) : R) • monomial R ω B (∑ i, a i)
  | 0, a => by simp [monomial_zero_eq_one]
  | n + 1, a => by
    have hs : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if i < j then B (a i) (a j) else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if i < j then B (a i.succ) (a j.succ) else 0) +
          B (a 0) (∑ i : Fin n, a i.succ) := by
      simp [Fin.sum_univ_succ, map_sum, Fin.succ_lt_succ_iff]
      ring
    rw [List.ofFn_succ, List.prod_cons, prod_ofFn_monomial (fun i => a i.succ), mul_smul_comm,
      monomial_mul_monomial, smul_smul, ← Units.val_mul, ← zpow_add, hs, Fin.sum_univ_succ a]

/-- Module `Canon.Skein.Teichmuller.Quantum.ChekhovFock`: `Z_x^m = Z_{m x}` when `B(x, x) = 0`.
Catalogue: qt-def-central-element-h-v-associated-to-a-vertex-of-the-triangulat. -/
theorem monomial_pow (x : E) (hx : B x x = 0) :
    ∀ m : ℕ, monomial R ω B x ^ m = monomial R ω B ((m : ℤ) • x)
  | 0 => by simp [monomial_zero_eq_one]
  | m + 1 => by
    rw [pow_succ, monomial_pow x hx m, monomial_mul_monomial, map_zsmul, LinearMap.smul_apply, hx,
      smul_zero, zpow_zero, Units.val_one, one_smul, Nat.cast_succ, add_smul, one_smul]

end Product

section Central

variable (Δ : CombinatorialTriangulation) (R : Type*) [CommRing R]

/-- Module `Canon.Skein.Teichmuller.Quantum.ChekhovFock`: the Weil–Petersson form vanishes on the
diagonal.
Catalogue: qt-def-central-element-h-v-associated-to-a-vertex-of-the-triangulat. -/
theorem weilPetersson_self (a : Δ.Edge → ℤ) : Δ.weilPetersson a a = 0 := by
  have h : Δ.weilPetersson a a = -Δ.weilPetersson a a := by
    simp only [CombinatorialTriangulation.weilPetersson, LinearMap.sum_apply, LinearMap.sub_apply,
      LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.proj_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  omega

/-- Module `Canon.Skein.Teichmuller.Quantum.ChekhovFock`: for any numbering `e_1, …, e_n` of the
edges, `H_v = ω^{-Σ_{i<j} k_i k_j σ_ij} Z_{e_1}^{k_1} ⋯ Z_{e_n}^{k_n}` with `k_i = k_{e_i}`,
`Z_e = Z_{δ_e}` the generator of `T^ω_λ` and `σ_ij = σ(δ_{e_i}, δ_{e_j})`, `σ = −weilPetersson`.
Catalogue: qt-def-central-element-h-v-associated-to-a-vertex-of-the-triangulat. -/
theorem centralElement_eq_prod (ω : Rˣ) (v : Δ.Vertex) {n : ℕ} (e : Fin n ≃ Δ.Edge) :
    Δ.centralElement R ω v =
      (↑(ω ^ (-∑ i, ∑ j, if i < j then
          (Δ.endpointCount v (e i) : ℤ) * Δ.endpointCount v (e j) *
            (-Δ.weilPetersson) (Pi.single (e i) 1) (Pi.single (e j) 1) else 0)) : R) •
        (List.ofFn fun i => monomial R ω (-Δ.weilPetersson) (Pi.single (e i) 1) ^
          Δ.endpointCount v (e i)).prod := by
  have hd : ∀ x : Δ.Edge → ℤ, (-Δ.weilPetersson) x x = 0 := fun x => by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, weilPetersson_self, neg_zero]
  simp only [monomial_pow ω _ _ (hd _)]
  rw [prod_ofFn_monomial, smul_smul, ← Units.val_mul, ← zpow_add]
  have hk : (∑ i, ((Δ.endpointCount v (e i) : ℕ) : ℤ) • (Pi.single (e i) 1 : Δ.Edge → ℤ)) =
      fun x => (Δ.endpointCount v x : ℤ) := by
    rw [Equiv.sum_comp e (fun x => ((Δ.endpointCount v x : ℕ) : ℤ) • (Pi.single x 1 : _ → ℤ))]
    funext y
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  rw [hk]
  have hz : ∀ s t : ℤ, s = t → -s + t = 0 := fun s t h => by rw [h, neg_add_cancel]
  rw [hz _ _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    split_ifs <;> ring), zpow_zero, Units.val_one, one_smul]
  rfl

end Central

end ChekhovFockFurtherChecks
