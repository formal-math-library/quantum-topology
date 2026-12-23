import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.PrincipalGraph.Norm.Sanity
import Canon.Published2.PrincipalGraphPair.Basic.Sanity
import Canon.Published2.Haagerup.Pair
import Canon.Published2.PrincipalGraph.PerronVector.Sanity
import Canon.Published2.PrincipalGraphPair.Perron

/-!
# Tests of the 4-partite graph with its dimensions

The dimensions satisfy the Perron–Frobenius condition on all four sides of the square whenever the
pair satisfies the associativity constraint and its base vertices have dual edges, as for every
subfactor. They do for the Haagerup pair, and they do not for two stars with different numbers of
leaves.
-/

namespace Published2.PrincipalGraphPair.PerronSanity

open Published2.PointedGraph

variable {V W : Type} [Fintype V] [Fintype W] (P : PrincipalGraphPair V W)

/-- The base vertices have dimension one. -/
theorem weight_base : P.perronFourGraphs.upperWeight P.principal.base = 1 ∧
    P.perronFourGraphs.lowerWeight P.dualPrincipal.base = 1 :=
  ⟨perronVector_base P.isConnected_principal, perronVector_base P.isConnected_dualPrincipal⟩

/-- An eigenvector of a finite connected graph without negative entries is a multiple of the
Perron–Frobenius vector. -/
theorem eq_mul_perronVector {G : PointedGraph V} (hG : G.IsConnected) {r : V → ℝ} {β : ℝ}
    (hr : ∀ v, 0 < r v) (h : ∀ v, ∑ w, (G.adj v w : ℝ) * r w = β * r v) (v : V) :
    r v = r G.base * perronVector G hG v := by
  rw [perronVector_eq hG (d := fun v => r v / r G.base) (δ := β) (fun v => div_pos (hr v) (hr _))
    (div_self (hr _).ne') fun v => ?_, mul_div_cancel₀ _ (hr _).ne']
  simp only [← mul_div_assoc, ← Finset.sum_div]
  rw [h v]

/-- Every vertex of a connected graph with at least two vertices has a neighbour. -/
theorem exists_adj_ne_zero {U : Type} [Nontrivial U] {G : PointedGraph U} (hG : G.IsConnected)
    (v : U) : ∃ w, G.adj v w ≠ 0 := by
  obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
  exact ⟨w, ((SimpleGraph.fromRel_adj _ _ _).1 hw).2.elim id fun h => by rwa [G.adj_comm]⟩

omit [Fintype V] [Fintype W] in
/-- When both graphs have at least two vertices, every vertex of the second graph has a vertical
edge. -/
theorem exists_vertical_ne_zero [Nontrivial V] [Nontrivial W] (w : W) :
    ∃ v, P.adj (P.dual (.inl v)) (P.dual (.inr w)) ≠ 0 := by
  obtain ⟨y, hy⟩ : ∃ y, P.adj (P.dual (.inr w)) y ≠ 0 := by
    cases P.dual (.inr w) with
    | inl a =>
      obtain ⟨b, hb⟩ := exists_adj_ne_zero P.isConnected_principal a
      exact ⟨.inl b, hb⟩
    | inr a =>
      obtain ⟨b, hb⟩ := exists_adj_ne_zero P.isConnected_dualPrincipal a
      exact ⟨.inr b, hb⟩
  rw [← P.dual_dual y] at hy
  cases h : P.dual y with
  | inl v => exact ⟨v, by rwa [P.adj_comm, ← h]⟩
  | inr w' => exact absurd (P.adj_dual_inr_inr w w') (h ▸ hy)

/-- The dimensions satisfy the Perron–Frobenius condition along the vertical edges and in the second
graph at the vertices of the second graph. -/
theorem sum_vertical_mul_perronVector [Nontrivial V] [Nontrivial W] (h : P.IsAssociative)
    (hb : ∀ v, P.adj (P.dual (.inl v)) (.inr P.dualPrincipal.base) =
      P.principal.adj v P.principal.base) {β : ℝ}
    (hβ : ∀ v, ∑ v', (P.principal.adj v v' : ℝ) *
      perronVector P.principal P.isConnected_principal v' =
        β * perronVector P.principal P.isConnected_principal v) (w : W) :
    ∑ v, (P.adj (P.dual (.inl v)) (P.dual (.inr w)) : ℝ) *
      perronVector P.principal P.isConnected_principal v =
        β * perronVector P.dualPrincipal P.isConnected_dualPrincipal w ∧
      ∑ c, (P.dualPrincipal.adj w c : ℝ) *
        perronVector P.dualPrincipal P.isConnected_dualPrincipal c =
          β * perronVector P.dualPrincipal P.isConnected_dualPrincipal w := by
  set u := perronVector P.principal P.isConnected_principal with hu
  have hu0 (v : V) : 0 < u v := perronVector_pos _ v
  rw [isAssociative_iff] at h
  have key (a : V) (d : W) :
      ∑ b, (P.principal.adj a b : ℝ) * P.adj (P.dual (.inl b)) (P.dual (.inr d)) =
      ∑ c, (P.adj (P.dual (.inl a)) (P.dual (.inr c)) : ℝ) * P.dualPrincipal.adj c d := by
    have := h (.inl a) (.inr d)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp [adj] at this
    exact_mod_cast this
  set r : W → ℝ := fun w => ∑ v, (P.adj (P.dual (.inl v)) (P.dual (.inr w)) : ℝ) * u v with hr
  have hr0 (w : W) : 0 < r w := by
    obtain ⟨v, hv⟩ := exists_vertical_ne_zero P w
    exact Finset.sum_pos' (fun v _ => mul_nonneg (Nat.cast_nonneg _) (hu0 v).le)
      ⟨v, Finset.mem_univ v, mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hv)) (hu0 v)⟩
  have hrβ (w : W) : ∑ c, (P.dualPrincipal.adj w c : ℝ) * r c = β * r w := by
    calc ∑ c, (P.dualPrincipal.adj w c : ℝ) * r c
        = ∑ v, (∑ c, (P.adj (P.dual (.inl v)) (P.dual (.inr c)) : ℝ) * P.dualPrincipal.adj c w) *
            u v := by
          simp only [hr, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun c _ => ?_
          rw [P.dualPrincipal.adj_comm w c]
          ring
      _ = ∑ b, (P.adj (P.dual (.inl b)) (P.dual (.inr w)) : ℝ) *
            ∑ v, P.principal.adj b v * u v := by
          simp only [← key, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun c _ => ?_
          rw [P.principal.adj_comm c v]
          ring
      _ = β * r w := by
          simp only [hβ, hr, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
  have h1 : r P.dualPrincipal.base = β := by
    have h2 := PrincipalGraphPair.Sanity.dual_base P.swap
    have h3 : P.dual (.inr P.dualPrincipal.base) = .inr P.dualPrincipal.base := by
      simpa [swap] using congrArg Sum.swap h2
    have h4 := hβ P.principal.base
    rw [hu, perronVector_base, mul_one] at h4
    simp only [hr, h3, hb, ← h4]
    exact Finset.sum_congr rfl fun v _ => by rw [P.principal.adj_comm]
  have h5 := eq_mul_perronVector P.isConnected_dualPrincipal hr0 hrβ
  have h6 : r P.dualPrincipal.base ≠ 0 := (hr0 _).ne'
  rw [h1] at h5 h6
  refine ⟨h5 w, mul_left_cancel₀ h6 ?_⟩
  rw [← h5 w, ← hrβ w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [h5 c]; ring

omit [Fintype V] [Fintype W] in
theorem adj_swap (x y : W ⊕ V) : P.swap.adj x y = P.adj x.swap y.swap := by
  cases x <;> cases y <;> rfl

omit [Fintype V] [Fintype W] in
theorem dual_swap (x : W ⊕ V) : P.swap.dual x = (P.dual x.swap).swap := rfl

/-- The associativity constraint does not change when the graphs are exchanged. -/
theorem isAssociative_swap (h : P.IsAssociative) : P.swap.IsAssociative := by
  rw [isAssociative_iff] at h ⊢
  intro x y
  have := h x.swap y.swap
  rw [← (Equiv.sumComm W V).sum_comp, ← (Equiv.sumComm W V).sum_comp] at this
  simpa [adj_swap, dual_swap] using this

/-- **The Perron–Frobenius condition.** For a pair that satisfies the associativity constraint and
whose base vertices have dual edges, the dimensions satisfy the Perron–Frobenius condition on all
four sides of the square, with the norm of the graphs as the factor. -/
theorem isPerronFrobenius_perronFourGraphs [Nontrivial V] [Nontrivial W] (h : P.IsAssociative)
    (hb : ∀ x, P.adj (P.dual x) (.inr P.dualPrincipal.base) = P.adj x (.inl P.principal.base)) :
    P.perronFourGraphs.IsPerronFrobenius P.principal.graphNorm.toReal
      P.principal.graphNorm.toReal := by
  have hβ := Published2.PerronVectorTest.sum_adj_mul_perronVector P.isConnected_principal
  set β := P.principal.graphNorm.toReal
  have h1 := sum_vertical_mul_perronVector P h (fun v => hb (.inl v)) hβ
  have hβ0 : 0 < β := by
    obtain ⟨v, hv⟩ := exists_adj_ne_zero P.isConnected_principal P.principal.base
    rw [← mul_one β, ← perronVector_base P.isConnected_principal, ← hβ]
    exact Finset.sum_pos' (fun v _ => mul_nonneg (Nat.cast_nonneg _) (perronVector_pos _ v).le)
      ⟨v, Finset.mem_univ v,
        mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hv)) (perronVector_pos _ v)⟩
  have hb' (w : W) : P.swap.adj (P.swap.dual (.inl w)) (.inr P.swap.dualPrincipal.base) =
      P.swap.principal.adj w P.swap.principal.base := by
    have := hb (P.dual (.inr w))
    rw [P.dual_dual] at this
    rw [adj_swap, dual_swap, Sum.swap_swap]
    exact this.symm
  have h2 := sum_vertical_mul_perronVector P.swap (isAssociative_swap P h) hb' fun w => (h1 w).2
  refine ⟨⟨hβ0, fun v => P.perronFourGraphs.upperWeight_pos v, hβ⟩,
    ⟨hβ0, fun w => P.perronFourGraphs.lowerWeight_pos w, fun w => (h1 w).2⟩, fun v => ?_,
    fun w => ?_⟩
  · refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) (h2 v).1
    rw [adj_swap, dual_swap, dual_swap, Sum.swap_swap, Sum.swap_swap, P.adj_comm]
    exact congrArg (fun n : ℕ => (n : ℝ) * _) (P.card_edge_fourGraphs _ v w)
  · refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (h1 w).1
    exact congrArg (fun n : ℕ => (n : ℝ) * _) (P.card_edge_fourGraphs _ v w)

/-! ### Examples -/

/-- The dimensions of the Haagerup pair satisfy the Perron–Frobenius condition on all four sides,
and the factor is the square root of the index `(5 + √13) / 2`. -/
theorem isPerronFrobenius_haagerup : Haagerup.pair.perronFourGraphs.IsPerronFrobenius
    √((5 + √13) / 2) √((5 + √13) / 2) := by
  have h := isPerronFrobenius_perronFourGraphs Haagerup.pair
    ((isAssociative_iff _).2 (by decide)) (by decide)
  rwa [show Haagerup.pair.principal = PointedGraph.haagerup from rfl,
    PointedGraph.graphNorm_haagerup, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h

/-- The second vertex of the Haagerup graph has the square root of the index as its dimension. -/
theorem upperWeight_haagerup_one :
    Haagerup.pair.perronFourGraphs.upperWeight 1 = √((5 + √13) / 2) :=
  congrFun (perronVector_eq Haagerup.pair.isConnected_principal PointedGraph.haagerupPerron_pos rfl
    PointedGraph.haagerup_adj_perron) 1

/-- The dimensions of a star with simple edges: the root of the number of leaves at the centre, and
one at the leaves. -/
theorem perronVector_star {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (h : (Sanity.star (fun _ : ι => 1) i₀).IsConnected) :
    perronVector _ h = fun x => x.elim √(Fintype.card ι) fun _ => 1 := by
  have : Nonempty ι := ⟨i₀⟩
  refine perronVector_eq (δ := √(Fintype.card ι)) h ?_ rfl ?_
  · rintro (_ | i)
    · exact Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
    · exact one_pos
  · rintro (_ | i) <;> simp [Sanity.star, Fintype.sum_option]

/-- The dimensions of the pair of `S₃`, with a star of its six elements: the centre has the
dimension `√6`, the elements have the dimension `1`. -/
theorem upperWeight_permThree (n : Fin 3 → ℕ) (hn : ∀ j, n j ≠ 0)
    (x : Option (Equiv.Perm (Fin 3))) :
    (Sanity.groupPair (Equiv.Perm (Fin 3)) n hn 0).perronFourGraphs.upperWeight x =
      x.elim √6 fun _ => 1 := by
  refine (congrFun (perronVector_star 1
    (Sanity.isLevel_star (fun _ => one_ne_zero) (1 : Equiv.Perm (Fin 3))).isConnected) x).trans ?_
  rw [Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

/-- Stars with six and with three leaves and without multiple edges have different norms, and their
dimensions do not satisfy the Perron–Frobenius condition. -/
theorem not_isPerronFrobenius_permThree (β d : ℝ) :
    ¬ (Sanity.groupPair (Equiv.Perm (Fin 3)) (fun _ => 1) (by decide)
      (0 : Fin 3)).perronFourGraphs.IsPerronFrobenius β d := by
  intro h
  have h1 := h.upper.2.2 (some 1)
  have h2 := h.lower.2.2 (some 0)
  have h3 (x : Option (Fin 3)) : (Sanity.groupPair (Equiv.Perm (Fin 3)) (fun _ => 1) (by decide)
      (0 : Fin 3)).perronFourGraphs.lowerWeight x = x.elim √3 fun _ => 1 := by
    refine (congrFun (perronVector_star 0
      (Sanity.isLevel_star (fun _ => one_ne_zero) (0 : Fin 3)).isConnected) x).trans ?_
    rw [Fintype.card_fin]
    norm_num
  rw [Fintype.sum_option] at h1 h2
  simp only [upperWeight_permThree, h3] at h1 h2
  change ((1 : ℕ) : ℝ) * √6 + ∑ _i, ((0 : ℕ) : ℝ) * 1 = β * 1 at h1
  change ((1 : ℕ) : ℝ) * √3 + ∑ _i, ((0 : ℕ) : ℝ) * 1 = β * 1 at h2
  have h4 : √6 = √3 := by simp_all
  exact absurd ((Real.sqrt_inj (by norm_num) (by norm_num)).1 h4) (by norm_num)

end Published2.PrincipalGraphPair.PerronSanity
