import Canon.Skein.Teichmuller.Fock.RibbonGraph

namespace FockRibbonGraph.FurtherChecks

/-- Every power of an involution `f` sends `x` to `x` or to `f x`. -/
theorem zpow_apply_cases {α : Type*} (f : Equiv.Perm α) (hf : ∀ x, f (f x) = x) (n : ℤ)
    (x : α) : (f ^ n) x = x ∨ (f ^ n) x = f x := by
  have h2 : f ^ (2 : ℤ) = 1 := by
    rw [zpow_two]
    exact Equiv.ext fun y => by rw [Equiv.Perm.mul_apply, hf, Equiv.Perm.one_apply]
  obtain ⟨k, r, hk, hr⟩ : ∃ k r : ℤ, n = 2 * k + r ∧ (r = 0 ∨ r = 1) :=
    ⟨n / 2, n % 2, by omega, by omega⟩
  subst hk
  rw [zpow_add, zpow_mul, h2, one_zpow, one_mul]
  rcases hr with rfl | rfl
  · left
    rw [zpow_zero, Equiv.Perm.one_apply]
  · right
    rw [zpow_one]

/-- For an involution `f`, `SameCycle f a b ↔ b = a ∨ b = f a`. -/
theorem sameCycle_iff_of_involutive {α : Type*} (f : Equiv.Perm α) (hf : ∀ x, f (f x) = x)
    (a b : α) : f.SameCycle a b ↔ b = a ∨ b = f a := by
  constructor
  · rintro ⟨n, rfl⟩
    exact zpow_apply_cases f hf n a
  · rintro (rfl | rfl)
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by rw [zpow_one]⟩

/-- For a fat graph, `SameCycle opp a b ↔ b = a ∨ b = opp a`. -/
theorem opp_sameCycle_iff (Γ : CombinatorialMap) (a b : Γ.H) :
    Γ.opp.SameCycle a b ↔ b = a ∨ b = Γ.opp a :=
  sameCycle_iff_of_involutive Γ.opp Γ.opp_opp a b

/-- `Γ.edge h = Γ.edge h'` iff `h' = h` or `h' = Γ.opp h`. -/
theorem edge_eq_edge_iff (Γ : CombinatorialMap) (h h' : Γ.H) :
    Γ.edge h = Γ.edge h' ↔ h' = h ∨ h' = Γ.opp h := by
  refine Iff.trans ?_ (sameCycle_iff_of_involutive Γ.opp Γ.opp_opp h h')
  constructor
  · intro he
    have he' : (Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.opp) h) =
        Quotient.mk (Equiv.Perm.SameCycle.setoid Γ.opp) h' := he
    exact Quotient.exact he'
  · intro hs
    exact Quotient.sound hs

/-- The edge class of `h` is the pair `{h, Γ.opp h}`. -/
theorem edge_fiber_eq (Γ : CombinatorialMap) (h : Γ.H) :
    {h' | Γ.edge h' = Γ.edge h} = {h, Γ.opp h} := by
  ext h'
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact eq_comm.trans (edge_eq_edge_iff Γ h h')

/-- Every edge class has exactly two elements. -/
theorem ncard_edge_fiber (Γ : CombinatorialMap) (h : Γ.H) :
    {h' | Γ.edge h' = Γ.edge h}.ncard = 2 := by
  rw [edge_fiber_eq, Set.ncard_pair (Γ.opp_ne h).symm]

/-- Every edge class has exactly two elements (as a subtype). -/
theorem nat_card_edge_fiber (Γ : CombinatorialMap) (h : Γ.H) :
    Nat.card {h' // Γ.edge h' = Γ.edge h} = 2 := by
  have h1 : Nat.card {h' // Γ.edge h' = Γ.edge h} = {h' | Γ.edge h' = Γ.edge h}.ncard := by
    first
    | exact (Nat.card_coe_set_eq _)
    | exact (Set.Nat.card_coe_set_eq _)
    | rfl
  rw [h1, ncard_edge_fiber]

/-- The edges of a fat graph form a finite type. -/
instance finiteEdge (Γ : CombinatorialMap) : Finite Γ.Edge :=
  inferInstanceAs (Finite (Quotient (Equiv.Perm.SameCycle.setoid Γ.opp)))

/-- Every fibre of `Γ.edge` over an edge has exactly two elements. -/
theorem nat_card_fiber (Γ : CombinatorialMap) (e : Γ.Edge) :
    Nat.card {h // Γ.edge h = e} = 2 := by
  obtain ⟨h0, rfl⟩ : ∃ h0, Γ.edge h0 = e := Quotient.exists_rep e
  exact nat_card_edge_fiber Γ h0

/-- There are twice as many half-edges as edges. -/
theorem card_H_eq_two_mul (Γ : CombinatorialMap) : Nat.card Γ.H = 2 * Nat.card Γ.Edge := by
  classical
  have hfib : ∀ e : Γ.Edge, Nat.card {h // Γ.edge h = e} = 2 := nat_card_fiber Γ
  haveI : Fintype Γ.Edge := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv Γ.edge),
    Nat.card_eq_fintype_card (α := Σ e : Γ.Edge, {h // Γ.edge h = e}), Fintype.card_sigma]
  simp only [← Nat.card_eq_fintype_card, hfib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]
  omega

/-- `Nat.card Γ.Edge = card H / 2`. -/
theorem nat_card_edge (Γ : CombinatorialMap) : Nat.card Γ.Edge = Fintype.card Γ.H / 2 := by
  rw [← Nat.card_eq_fintype_card, card_H_eq_two_mul]
  omega

/-- `Γ.Edge` is equivalent to the set of pairs `{h, opp h}`: an edge goes to its class. -/
noncomputable def edgeEquivPairs (Γ : CombinatorialMap) :
    Γ.Edge ≃ {s : Set Γ.H // ∃ h, s = {h, Γ.opp h}} :=
  Equiv.ofBijective (fun e => ⟨{h | Γ.edge h = e}, by
      obtain ⟨h0, rfl⟩ : ∃ h0, Γ.edge h0 = e := Quotient.exists_rep e
      exact ⟨h0, edge_fiber_eq Γ h0⟩⟩) (by
    constructor
    · intro e e' hee
      obtain ⟨h0, rfl⟩ : ∃ h0, Γ.edge h0 = e := Quotient.exists_rep e
      have hv : {h | Γ.edge h = Γ.edge h0} = {h | Γ.edge h = e'} := congrArg Subtype.val hee
      have hmem : h0 ∈ {h | Γ.edge h = e'} := by
        rw [← hv]
        simp only [Set.mem_setOf_eq]
      exact hmem
    · rintro ⟨s, h0, rfl⟩
      exact ⟨Γ.edge h0, Subtype.ext (edge_fiber_eq Γ h0)⟩)

/-- The class of `Γ.edge h` under `edgeEquivPairs` is `{h, Γ.opp h}`. -/
theorem edgeEquivPairs_edge (Γ : CombinatorialMap) (h : Γ.H) :
    ((edgeEquivPairs Γ (Γ.edge h)) : Set Γ.H) = {h, Γ.opp h} :=
  edge_fiber_eq Γ h

end FockRibbonGraph.FurtherChecks
