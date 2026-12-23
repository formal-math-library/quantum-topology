import Canon.Topology.ThreeManifold.TuraevViro.Coloring


noncomputable section

open QuantumGroup TuraevViro

universe u

namespace QuantumGroup

theorem max_four_comp_perm (T : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) :
    max (max (T (π 0)) (T (π 1))) (max (T (π 2)) (T (π 3))) =
      max (max (T 0) (T 1)) (max (T 2) (T 3)) := by
  have key : ∀ (T : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)),
      max (max (T (π 0)) (T (π 1))) (max (T (π 2)) (T (π 3))) ≤
        max (max (T 0) (T 1)) (max (T 2) (T 3)) := by
    intro T π
    have h : ∀ a, T a ≤ max (max (T 0) (T 1)) (max (T 2) (T 3)) := by
      intro a
      fin_cases a <;> simp
    exact max_le (max_le (h _) (h _)) (max_le (h _) (h _))
  refine le_antisymm (key T π) ?_
  simpa using key (fun a => T (π a)) π⁻¹

theorem min_three_comp_perm (Q : Fin 3 → ℕ) (ρ : Equiv.Perm (Fin 3)) :
    min (Q (ρ 0)) (min (Q (ρ 1)) (Q (ρ 2))) = min (Q 0) (min (Q 1) (Q 2)) := by
  have key : ∀ (Q : Fin 3 → ℕ) (ρ : Equiv.Perm (Fin 3)),
      min (Q 0) (min (Q 1) (Q 2)) ≤ min (Q (ρ 0)) (min (Q (ρ 1)) (Q (ρ 2))) := by
    intro Q ρ
    have h : ∀ b, min (Q 0) (min (Q 1) (Q 2)) ≤ Q b := by
      intro b
      fin_cases b <;> simp
    exact le_min (h _) (le_min (h _) (h _))
  refine le_antisymm ?_ (key Q ρ)
  simpa using key (fun b => Q (ρ b)) ρ⁻¹

theorem tetrahedralCoefficient_eq_of_sums (q : ℂˣ) (i j k l m n i' j' k' l' m' n' : ℕ)
    (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
    (hT : ∀ a, racahFaceSum i' j' k' l' m' n' a = racahFaceSum i j k l m n (π a))
    (hQ : ∀ b, racahQuadSum i' j' k' l' m' n' b = racahQuadSum i j k l m n (ρ b))
    (hP : balancedFactorial q i' * balancedFactorial q j' * balancedFactorial q k' *
        balancedFactorial q l' * balancedFactorial q m' * balancedFactorial q n' =
      balancedFactorial q i * balancedFactorial q j * balancedFactorial q k *
        balancedFactorial q l * balancedFactorial q m * balancedFactorial q n) :
    tetrahedralCoefficient q i' j' k' l' m' n' = tetrahedralCoefficient q i j k l m n := by
  have hA : (∏ a, ∏ b, balancedFactorial q (racahQuadSum i' j' k' l' m' n' b -
      racahFaceSum i' j' k' l' m' n' a)) =
        ∏ a, ∏ b,
          balancedFactorial q (racahQuadSum i j k l m n b - racahFaceSum i j k l m n a) := by
    refine Fintype.prod_equiv π _ _ (fun a => ?_)
    refine Fintype.prod_equiv ρ _ _ (fun b => ?_)
    rw [hT, hQ]
  have hS : sixJSymbol q i' j' k' l' m' n' = sixJSymbol q i j k l m n := by
    unfold sixJSymbol racahSum
    dsimp only
    rw [hT 0, hT 1, hT 2, hT 3, hQ 0, hQ 1, hQ 2, max_four_comp_perm, min_three_comp_perm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Fintype.prod_equiv π (fun a => balancedFactorial q (z - racahFaceSum i' j' k' l' m' n' a))
        (fun a => balancedFactorial q (z - racahFaceSum i j k l m n a)) (fun a => by rw [hT]),
      Fintype.prod_equiv ρ (fun b => balancedFactorial q (racahQuadSum i' j' k' l' m' n' b - z))
        (fun b => balancedFactorial q (racahQuadSum i j k l m n b - z)) (fun b => by rw [hQ])]
  unfold tetrahedralCoefficient
  rw [hA, hP, hS]

theorem tetrahedralCoefficient_swap_vertex_one_two (q : ℂˣ) (i j k l m n : ℕ) :
    tetrahedralCoefficient q i k j l n m = tetrahedralCoefficient q i j k l m n := by
  refine tetrahedralCoefficient_eq_of_sums q _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 2 3)
    (Equiv.swap 0 1) ?_ ?_ (by ring)
  · intro a
    fin_cases a <;> simp [racahFaceSum, Equiv.swap_apply_of_ne_of_ne] <;> omega
  · intro b
    fin_cases b
    all_goals simp [racahQuadSum, Equiv.swap_apply_of_ne_of_ne]
    all_goals omega

theorem tetrahedralCoefficient_swap_vertex_two_three (q : ℂˣ) (i j k l m n : ℕ) :
    tetrahedralCoefficient q j i k m l n = tetrahedralCoefficient q i j k l m n := by
  refine tetrahedralCoefficient_eq_of_sums q _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 1 2)
    (Equiv.swap 1 2) ?_ ?_ (by ring)
  · intro a
    fin_cases a <;> simp [racahFaceSum, Equiv.swap_apply_of_ne_of_ne] <;> omega
  · intro b
    fin_cases b
    all_goals simp [racahQuadSum, Equiv.swap_apply_of_ne_of_ne]
    all_goals omega

theorem tetrahedralCoefficient_swap_vertex_three_four (q : ℂˣ) (i j k l m n : ℕ) :
    tetrahedralCoefficient q i n m l k j = tetrahedralCoefficient q i j k l m n := by
  refine tetrahedralCoefficient_eq_of_sums q _ _ _ _ _ _ _ _ _ _ _ _ (Equiv.swap 0 1)
    (Equiv.swap 0 1) ?_ ?_ (by ring)
  · intro a
    fin_cases a <;> simp [racahFaceSum, Equiv.swap_apply_of_ne_of_ne] <;> omega
  · intro b
    fin_cases b <;> simp [racahQuadSum, Equiv.swap_apply_of_ne_of_ne] <;> omega

end QuantumGroup

namespace TuraevViro

def tetrahedronEdgeMap (σ : Equiv.Perm (Fin 4)) (e : TetrahedronEdge) : TetrahedronEdge :=
  ⟨(e : Sym2 (Fin 4)).map σ, by
    rw [Sym2.isDiag_map σ.injective]
    exact e.2⟩

theorem tetrahedronEdgeMap_tetrahedronEdge (σ : Equiv.Perm (Fin 4)) (k l : Fin 4) (h : k ≠ l) :
    tetrahedronEdgeMap σ (tetrahedronEdge k l h) =
      tetrahedronEdge (σ k) (σ l) (σ.injective.ne h) :=
  Subtype.ext (Sym2.map_mk σ k l)

theorem tetrahedronEdgeMap_mul (σ τ : Equiv.Perm (Fin 4)) (e : TetrahedronEdge) :
    tetrahedronEdgeMap (σ * τ) e = tetrahedronEdgeMap σ (tetrahedronEdgeMap τ e) :=
  Subtype.ext (by simp [tetrahedronEdgeMap, Sym2.map_map, Equiv.Perm.coe_mul])

theorem tetrahedronEdgeMap_one (e : TetrahedronEdge) : tetrahedronEdgeMap 1 e = e :=
  Subtype.ext (by simp [tetrahedronEdgeMap])

theorem tetrahedralCoefficient_edgeMap_swap_zero_one (q : ℂˣ) (x : TetrahedronEdge → ℕ) :
    tetrahedralCoefficient q (x (tetrahedronEdgeMap (Equiv.swap 0 1) (tetrahedronEdge 0 1)))
      (x (tetrahedronEdgeMap (Equiv.swap 0 1) (tetrahedronEdge 0 2)))
      (x (tetrahedronEdgeMap (Equiv.swap 0 1) (tetrahedronEdge 1 2)))
      (x (tetrahedronEdgeMap (Equiv.swap 0 1) (tetrahedronEdge 2 3)))
      (x (tetrahedronEdgeMap (Equiv.swap 0 1) (tetrahedronEdge 1 3)))
      (x (tetrahedronEdgeMap (Equiv.swap 0 1) (tetrahedronEdge 0 3))) =
    tetrahedralCoefficient q (x (tetrahedronEdge 0 1)) (x (tetrahedronEdge 0 2))
      (x (tetrahedronEdge 1 2)) (x (tetrahedronEdge 2 3)) (x (tetrahedronEdge 1 3))
      (x (tetrahedronEdge 0 3)) := by
  have h1 : tetrahedronEdgeMap (Equiv.swap 0 1) (tetrahedronEdge 0 1) = tetrahedronEdge 0 1 := by
    decide
  have h2 : tetrahedronEdgeMap (Equiv.swap 0 1) (tetrahedronEdge 0 2) = tetrahedronEdge 1 2 := by
    decide
  have h3 : tetrahedronEdgeMap (Equiv.swap 0 1) (tetrahedronEdge 1 2) = tetrahedronEdge 0 2 := by
    decide
  have h4 : tetrahedronEdgeMap (Equiv.swap 0 1) (tetrahedronEdge 2 3) = tetrahedronEdge 2 3 := by
    decide
  have h5 : tetrahedronEdgeMap (Equiv.swap 0 1) (tetrahedronEdge 1 3) = tetrahedronEdge 0 3 := by
    decide
  have h6 : tetrahedronEdgeMap (Equiv.swap 0 1) (tetrahedronEdge 0 3) = tetrahedronEdge 1 3 := by
    decide
  rw [h1, h2, h3, h4, h5, h6]
  exact tetrahedralCoefficient_swap_vertex_one_two q _ _ _ _ _ _

theorem tetrahedralCoefficient_edgeMap_swap_one_two (q : ℂˣ) (x : TetrahedronEdge → ℕ) :
    tetrahedralCoefficient q (x (tetrahedronEdgeMap (Equiv.swap 1 2) (tetrahedronEdge 0 1)))
      (x (tetrahedronEdgeMap (Equiv.swap 1 2) (tetrahedronEdge 0 2)))
      (x (tetrahedronEdgeMap (Equiv.swap 1 2) (tetrahedronEdge 1 2)))
      (x (tetrahedronEdgeMap (Equiv.swap 1 2) (tetrahedronEdge 2 3)))
      (x (tetrahedronEdgeMap (Equiv.swap 1 2) (tetrahedronEdge 1 3)))
      (x (tetrahedronEdgeMap (Equiv.swap 1 2) (tetrahedronEdge 0 3))) =
    tetrahedralCoefficient q (x (tetrahedronEdge 0 1)) (x (tetrahedronEdge 0 2))
      (x (tetrahedronEdge 1 2)) (x (tetrahedronEdge 2 3)) (x (tetrahedronEdge 1 3))
      (x (tetrahedronEdge 0 3)) := by
  have h1 : tetrahedronEdgeMap (Equiv.swap 1 2) (tetrahedronEdge 0 1) = tetrahedronEdge 0 2 := by
    decide
  have h2 : tetrahedronEdgeMap (Equiv.swap 1 2) (tetrahedronEdge 0 2) = tetrahedronEdge 0 1 := by
    decide
  have h3 : tetrahedronEdgeMap (Equiv.swap 1 2) (tetrahedronEdge 1 2) = tetrahedronEdge 1 2 := by
    decide
  have h4 : tetrahedronEdgeMap (Equiv.swap 1 2) (tetrahedronEdge 2 3) = tetrahedronEdge 1 3 := by
    decide
  have h5 : tetrahedronEdgeMap (Equiv.swap 1 2) (tetrahedronEdge 1 3) = tetrahedronEdge 2 3 := by
    decide
  have h6 : tetrahedronEdgeMap (Equiv.swap 1 2) (tetrahedronEdge 0 3) = tetrahedronEdge 0 3 := by
    decide
  rw [h1, h2, h3, h4, h5, h6]
  exact tetrahedralCoefficient_swap_vertex_two_three q _ _ _ _ _ _

theorem tetrahedralCoefficient_edgeMap_swap_two_three (q : ℂˣ) (x : TetrahedronEdge → ℕ) :
    tetrahedralCoefficient q (x (tetrahedronEdgeMap (Equiv.swap 2 3) (tetrahedronEdge 0 1)))
      (x (tetrahedronEdgeMap (Equiv.swap 2 3) (tetrahedronEdge 0 2)))
      (x (tetrahedronEdgeMap (Equiv.swap 2 3) (tetrahedronEdge 1 2)))
      (x (tetrahedronEdgeMap (Equiv.swap 2 3) (tetrahedronEdge 2 3)))
      (x (tetrahedronEdgeMap (Equiv.swap 2 3) (tetrahedronEdge 1 3)))
      (x (tetrahedronEdgeMap (Equiv.swap 2 3) (tetrahedronEdge 0 3))) =
    tetrahedralCoefficient q (x (tetrahedronEdge 0 1)) (x (tetrahedronEdge 0 2))
      (x (tetrahedronEdge 1 2)) (x (tetrahedronEdge 2 3)) (x (tetrahedronEdge 1 3))
      (x (tetrahedronEdge 0 3)) := by
  have h1 : tetrahedronEdgeMap (Equiv.swap 2 3) (tetrahedronEdge 0 1) = tetrahedronEdge 0 1 := by
    decide
  have h2 : tetrahedronEdgeMap (Equiv.swap 2 3) (tetrahedronEdge 0 2) = tetrahedronEdge 0 3 := by
    decide
  have h3 : tetrahedronEdgeMap (Equiv.swap 2 3) (tetrahedronEdge 1 2) = tetrahedronEdge 1 3 := by
    decide
  have h4 : tetrahedronEdgeMap (Equiv.swap 2 3) (tetrahedronEdge 2 3) = tetrahedronEdge 2 3 := by
    decide
  have h5 : tetrahedronEdgeMap (Equiv.swap 2 3) (tetrahedronEdge 1 3) = tetrahedronEdge 1 2 := by
    decide
  have h6 : tetrahedronEdgeMap (Equiv.swap 2 3) (tetrahedronEdge 0 3) = tetrahedronEdge 0 2 := by
    decide
  rw [h1, h2, h3, h4, h5, h6]
  exact tetrahedralCoefficient_swap_vertex_three_four q _ _ _ _ _ _

theorem tetrahedralCoefficient_edgeMap (q : ℂˣ) (σ : Equiv.Perm (Fin 4))
    (x : TetrahedronEdge → ℕ) :
    tetrahedralCoefficient q (x (tetrahedronEdgeMap σ (tetrahedronEdge 0 1)))
      (x (tetrahedronEdgeMap σ (tetrahedronEdge 0 2)))
      (x (tetrahedronEdgeMap σ (tetrahedronEdge 1 2)))
      (x (tetrahedronEdgeMap σ (tetrahedronEdge 2 3)))
      (x (tetrahedronEdgeMap σ (tetrahedronEdge 1 3)))
      (x (tetrahedronEdgeMap σ (tetrahedronEdge 0 3))) =
    tetrahedralCoefficient q (x (tetrahedronEdge 0 1)) (x (tetrahedronEdge 0 2))
      (x (tetrahedronEdge 1 2)) (x (tetrahedronEdge 2 3)) (x (tetrahedronEdge 1 3))
      (x (tetrahedronEdge 0 3)) := by
  have hσ : σ ∈ Submonoid.closure
      (Set.range fun i : Fin 3 => Equiv.swap (Fin.castSucc i) (Fin.succ i)) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top σ
  revert x
  induction hσ using Submonoid.closure_induction with
  | mem τ hτ =>
    obtain ⟨i, rfl⟩ := hτ
    intro x
    fin_cases i
    · exact tetrahedralCoefficient_edgeMap_swap_zero_one q x
    · exact tetrahedralCoefficient_edgeMap_swap_one_two q x
    · exact tetrahedralCoefficient_edgeMap_swap_two_three q x
  | one =>
    intro x
    simp only [tetrahedronEdgeMap_one]
  | mul σ τ _ _ hσ hτ =>
    intro x
    simp only [tetrahedronEdgeMap_mul]
    exact (hτ (fun e => x (tetrahedronEdgeMap σ e))).trans (hσ x)

theorem tetrahedralCoefficient_perm_vertices (q : ℂˣ) (σ : Equiv.Perm (Fin 4))
    (x : TetrahedronEdge → ℕ) :
    tetrahedralCoefficient q (x (tetrahedronEdge (σ 0) (σ 1) (σ.injective.ne (by decide))))
      (x (tetrahedronEdge (σ 0) (σ 2) (σ.injective.ne (by decide))))
      (x (tetrahedronEdge (σ 1) (σ 2) (σ.injective.ne (by decide))))
      (x (tetrahedronEdge (σ 2) (σ 3) (σ.injective.ne (by decide))))
      (x (tetrahedronEdge (σ 1) (σ 3) (σ.injective.ne (by decide))))
      (x (tetrahedronEdge (σ 0) (σ 3) (σ.injective.ne (by decide)))) =
    tetrahedralCoefficient q (x (tetrahedronEdge 0 1)) (x (tetrahedronEdge 0 2))
      (x (tetrahedronEdge 1 2)) (x (tetrahedronEdge 2 3)) (x (tetrahedronEdge 1 3))
      (x (tetrahedronEdge 0 3)) := by
  simpa only [tetrahedronEdgeMap_tetrahedronEdge] using tetrahedralCoefficient_edgeMap q σ x

end TuraevViro

namespace TetrahedralGluing

variable {τ : Type u} (g : TetrahedralGluing τ)

theorem tetrahedronWeight_eq_perm_vertices (q : ℂˣ) (c : g.Edge → ℕ) (t : τ)
    (σ : Equiv.Perm (Fin 4)) :
    tetrahedralCoefficient q
      (g.tetrahedronColoring c t (tetrahedronEdge (σ 0) (σ 1) (σ.injective.ne (by decide))))
      (g.tetrahedronColoring c t (tetrahedronEdge (σ 0) (σ 2) (σ.injective.ne (by decide))))
      (g.tetrahedronColoring c t (tetrahedronEdge (σ 1) (σ 2) (σ.injective.ne (by decide))))
      (g.tetrahedronColoring c t (tetrahedronEdge (σ 2) (σ 3) (σ.injective.ne (by decide))))
      (g.tetrahedronColoring c t (tetrahedronEdge (σ 1) (σ 3) (σ.injective.ne (by decide))))
      (g.tetrahedronColoring c t (tetrahedronEdge (σ 0) (σ 3) (σ.injective.ne (by decide)))) =
    g.tetrahedronWeight q c t :=
  tetrahedralCoefficient_perm_vertices q σ (g.tetrahedronColoring c t)

theorem tetrahedronWeight_eq_of_relabel (q : ℂˣ) (c : g.Edge → ℕ) (t t' : τ)
    (σ : Equiv.Perm (Fin 4)) (h : ∀ (k l : Fin 4) (hkl : k ≠ l),
      c (g.edge t' k l hkl) = c (g.edge t (σ k) (σ l) (σ.injective.ne hkl))) :
    g.tetrahedronWeight q c t' = g.tetrahedronWeight q c t := by
  rw [← g.tetrahedronWeight_eq_perm_vertices q c t σ]
  simp only [tetrahedronWeight, tetrahedronColoring]
  rw [show c (Quot.mk g.EdgeGlued (t', tetrahedronEdge 0 1)) = _ from h 0 1 (by decide),
    show c (Quot.mk g.EdgeGlued (t', tetrahedronEdge 0 2)) = _ from h 0 2 (by decide),
    show c (Quot.mk g.EdgeGlued (t', tetrahedronEdge 1 2)) = _ from h 1 2 (by decide),
    show c (Quot.mk g.EdgeGlued (t', tetrahedronEdge 2 3)) = _ from h 2 3 (by decide),
    show c (Quot.mk g.EdgeGlued (t', tetrahedronEdge 1 3)) = _ from h 1 3 (by decide),
    show c (Quot.mk g.EdgeGlued (t', tetrahedronEdge 0 3)) = _ from h 0 3 (by decide)]
  rfl

theorem tetrahedronWeight_relabel_of_isAdmissibleColoring (r : ℕ) (q : ℂˣ) (c : g.Edge → ℕ)
    (_hc : g.IsAdmissibleColoring r c) (t t' : τ) (σ : Equiv.Perm (Fin 4))
    (h : ∀ (k l : Fin 4) (hkl : k ≠ l),
      c (g.edge t' k l hkl) = c (g.edge t (σ k) (σ l) (σ.injective.ne hkl))) :
    g.tetrahedronWeight q c t' = g.tetrahedronWeight q c t :=
  g.tetrahedronWeight_eq_of_relabel q c t t' σ h

end TetrahedralGluing
