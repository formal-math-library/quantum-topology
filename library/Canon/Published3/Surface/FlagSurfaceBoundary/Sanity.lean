import Canon.Published3.Surface.FlagSurfaceBoundary
import Canon.Lemmas.Links3.Surface.FlagSurfaceBoundary

/-!
# Tests for the boundary of a surface given by flags
-/

namespace Published3.FlagSurfaceBoundarySanity

open NormalSurfaces.Knottedness

variable {Φ : Type*}

/-! ### The double -/

/-- The double has no boundary. -/
theorem boundary_double (S : FlagSurface Φ) : S.double.boundary = ∅ := by
  classical
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have h : S.double.switch 2 x = x := hx
  rw [S.double_switch.2.2] at h
  exact S.isBorderedSurface.isFlagSurface_double.ne₂ x h

/-- The Euler characteristic of the double is twice that of the surface. -/
theorem eulerChar_double [Finite Φ] (S : FlagSurface Φ) : S.double.eulerChar = 2 * S.eulerChar :=
  S.eulerChar_double

/-- The double of a connected surface is connected if the surface has a boundary. -/
theorem component_double (S : FlagSurface Φ) (x : Φ) (hx : S.switch 2 x = x)
    (h : S.component x = Set.univ) (y : Φ × Bool) : S.double.component y = Set.univ := by
  classical
  rw [FlagSurface.isConnected_iff] at h ⊢
  obtain ⟨h0, h1, h2⟩ := S.double_switch
  rw [h0, h1, h2]
  exact S.isBorderedSurface.isConnected_double h hx

/-- The double of a surface without boundary is two copies of it. -/
theorem component_double_of_closed (S : FlagSurface Φ) (h : ∀ x, S.switch 2 x ≠ x) (x : Φ)
    (i : Bool) : S.double.component (x, i) = S.component x ×ˢ {i} := by
  have hs : ∀ k y j, S.double.switch k (y, j) = (S.switch k y, j) := by
    intro k y j
    have : S.switch k y ≠ y := by
      fin_cases k
      exacts [S.switch_zero_ne y, S.switch_one_ne y, h y]
    exact Prod.ext rfl (if_neg this)
  refine subset_antisymm (FlagSurface.component_subset ⟨MulAction.mem_orbit_self x, rfl⟩ ?_) ?_
  · rintro k ⟨y, _⟩ ⟨hy, rfl⟩
    rw [hs]
    exact ⟨FlagSurface.switch_mem_component_iff.2 hy, rfl⟩
  · rintro ⟨y, _⟩ ⟨hy, rfl⟩
    refine FlagSurface.component_subset (A := {y | (y, _) ∈ S.double.component (x, _)})
      (MulAction.mem_orbit_self _) (fun k y hy => ?_) hy
    rw [Set.mem_ofPred_eq, ← hs]
    exact FlagSurface.switch_mem_component_iff.2 hy

/-! ### Discs -/

/-- **A polygon is a disc.**  So is every connected surface in which no side is glued. -/
theorem polygon [Finite Φ] (S : FlagSurface Φ) (x : Φ) (h : ∀ y, S.switch 2 y = y)
    (hx : S.component x = Set.univ) : S.IsDisc :=
  ⟨⟨x, h x, hx⟩, FlagSurface.eulerChar_of_polygon h hx⟩

/-- **A disc has one boundary circle.** -/
theorem card_boundaryComponent_of_isDisc [Finite Φ] (S : FlagSurface Φ) (h : S.IsDisc) :
    Nat.card S.BoundaryComponent = 1 := by
  obtain ⟨⟨x, hx, hc⟩, hχ⟩ := h
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨Quot.mk _ ⟨x, hx⟩⟩⟩
  rintro ⟨y, hy⟩ ⟨z, hz⟩
  refine FlagSurface.boundaryComponent_mk_eq_iff.2 ?_
  rw [FlagSurface.eulerChar_eq] at hχ
  exact S.isBorderedSurface.boundarySetoid_of_eulerChar_eq_one (FlagSurface.isConnected_iff.1 hc)
    hχ hy hz

/-! ### The annulus and the Möbius band -/

/-- **The annulus and the Möbius band.**  The sides of a square have the numbers `0, 1, 2, 3`.  If
the sides `1` and `3` are glued then the Euler characteristic is zero, and the boundary is two
circles or one, by the direction in which the sides are glued. -/
theorem annulus_moebius (S : FlagSurface (Fin 4 × Bool)) (h0 : ∀ i e, S.switch 0 (i, e) = (i, !e))
    (h1 : ∀ i, S.switch 1 (i, true) = (i + 1, false)) (h2 : ∀ e, S.switch 2 (0, e) = (0, e))
    (h2' : ∀ e, S.switch 2 (2, e) = (2, e)) (h3 : ∀ e, (S.switch 2 (1, e)).1 = 3) :
    S.eulerChar = 0 ∧
      (S.switch 2 (1, true) = (3, false) → Nat.card S.BoundaryComponent = 2) ∧
      (S.switch 2 (1, true) = (3, true) → Nat.card S.BoundaryComponent = 1) := by
  have h1' : ∀ i, S.switch 1 (i, false) = (i - 1, true) := fun i => by
    have := h1 (i - 1)
    rw [sub_add_cancel] at this
    rw [← this, S.switch_switch]
  obtain ⟨b, hb⟩ : ∃ b, S.switch 2 (1, true) = (3, b) := ⟨_, Prod.ext (h3 true) rfl⟩
  have h4 : ∀ e, S.switch 2 (1, e) = (3, xor (!e) b) := fun e => by
    cases e
    · rw [show ((1, false) : Fin 4 × Bool) = S.switch 0 (1, true) from (h0 1 true).symm,
        ← S.switch_comm, hb, h0]
      cases b <;> rfl
    · simpa using hb
  have h4' : ∀ e, S.switch 2 (3, e) = (1, xor (!e) b) := fun e => by
    rw [← S.switch_switch 2 (1, xor (!e) b), h4]
    congr 2
    cases b <;> cases e <;> rfl
  have hfix : ∀ x, S.switch 2 x = x ↔ x.1 = 0 ∨ x.1 = 2 := by
    rintro ⟨i, e⟩
    fin_cases i <;> simp [h2, h2', h4, h4']
  have hcard : Nat.card {x // S.switch 2 x = x} = 4 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hfix), Nat.card_eq_fintype_card]
    decide
  have hedge : ∀ i e e', S.cellOf 1 (i, e) = S.cellOf 1 (i, e') := fun i e e' => by
    by_cases h : e' = e
    · rw [h]
    · rw [Bool.eq_not_of_ne h, ← h0, FlagSurface.cellOf_switch (by decide)]
  refine ⟨?_, fun ha => ?_, fun hm => ?_⟩
  · have hV := S.two_mul_card_boundary_vertices
    have hE := S.four_mul_card_edges
    rw [hcard] at hV hE
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun v => ?_)] at hV
    · have hF : ∀ x, S.cellOf 2 x = S.cellOf 2 (0, true) := by
        have hf : ∀ i e, S.cellOf 2 (i, e) = S.cellOf 2 (i, true) := fun i e => by
          cases e
          · rw [← FlagSurface.cellOf_switch (j := 0) (by decide), h0, Bool.not_false]
          · rfl
        have hi : ∀ i, S.cellOf 2 (i + 1, true) = S.cellOf 2 (i, true) := fun i => by
          rw [← hf _ false, ← h1, FlagSurface.cellOf_switch (by decide)]
        rintro ⟨i, e⟩
        rw [hf]
        fin_cases i
        · rfl
        · exact hi 0
        · exact (hi 1).trans (hi 0)
        · exact (hi 2).trans ((hi 1).trans (hi 0))
      have hF' : Nat.card (S.Cell 2) = 1 := by
        rw [← Nat.card_unique (α := Unit)]
        exact FlagSurface.card_cell_of_name (fun _ => ()) (fun _ => ⟨(0, true), rfl⟩)
          (fun _ _ _ => rfl) fun y z _ => (hF y).trans (hF z).symm
      rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool),
        Fintype.card_bool] at hE
      rw [FlagSurface.eulerChar, hF']
      omega
    · obtain ⟨x, rfl⟩ := S.cellOf_surjective 0 v
      by_cases hx : S.switch 2 x = x
      · exact ⟨x, hx, rfl⟩
      · refine ⟨S.switch 1 x, (hfix _).2 ?_, FlagSurface.cellOf_switch (by decide) x⟩
        obtain ⟨i, e⟩ := x
        rw [hfix] at hx
        cases e
        · rw [h1']
          revert i
          decide
        · rw [h1]
          revert i
          decide
  · obtain rfl : b = false := congrArg Prod.snd (hb.symm.trans ha)
    let n : Fin 4 × Bool → Bool := fun x => ![true, !x.2, false, x.2] x.1
    have hn : ∀ x y : S.boundary, S.cellOf 0 (x : Fin 4 × Bool) = S.cellOf 0 (y : Fin 4 × Bool) ∨
        S.cellOf 1 (x : Fin 4 × Bool) = S.cellOf 1 (y : Fin 4 × Bool) → n x = n y := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ (h | h)
      · refine FlagSurface.eq_of_cellOf_eq (fun j hj z => ?_) h
        obtain ⟨i, e⟩ := z
        obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
        · cases e
          · rw [h1']
            revert i
            decide
          · rw [h1]
            revert i
            decide
        · fin_cases i <;> simp [h2, h2', h4, h4', n]
      · have hx' : S.switch 2 x = x := hx
        have hy' : y = x ∨ y = S.switch 0 x := by
          have := FlagSurface.cellOf_one_eq_iff.1 h
          rw [hx'] at this
          tauto
        change n x = n y
        obtain ⟨i, e⟩ := x
        rcases hy' with hy' | hy'
        · rw [hy']
        · rw [hy', h0]
          obtain rfl | rfl : i = 0 ∨ i = 2 := (hfix _).1 hx
          · rfl
          · rfl
    rw [← Fintype.card_bool, ← Nat.card_eq_fintype_card]
    refine Nat.card_eq_of_bijective (Quot.lift (fun x : S.boundary => n x) hn) ⟨?_, ?_⟩
    · rintro ⟨⟨i, e⟩, hx⟩ ⟨⟨i', e'⟩, hy⟩ h
      have hi : i = i' := by
        obtain rfl | rfl : i = 0 ∨ i = 2 := (hfix _).1 hx <;>
          obtain rfl | rfl : i' = 0 ∨ i' = 2 := (hfix _).1 hy <;> revert h <;> simp [n]
      subst hi
      exact Quot.sound (Or.inr (hedge i e e'))
    · rintro (_ | _)
      · exact ⟨Quot.mk _ ⟨(2, true), h2' true⟩, rfl⟩
      · exact ⟨Quot.mk _ ⟨(0, true), h2 true⟩, rfl⟩
  · obtain rfl : b = true := congrArg Prod.snd (hb.symm.trans hm)
    have h02 : S.cellOf 0 (2, true) = S.cellOf 0 (0, true) := by
      rw [← FlagSurface.cellOf_switch (j := 1) (by decide) (2, true), h1,
        ← FlagSurface.cellOf_switch (j := 2) (by decide), show (2 : Fin 4) + 1 = 3 from rfl, h4',
        ← FlagSurface.cellOf_switch (j := 1) (by decide)]
      exact congrArg _ (h1' 1)
    have hall : ∀ x : S.boundary,
        (Quot.mk _ x : S.BoundaryComponent) = Quot.mk _ ⟨(0, true), h2 true⟩ := by
      rintro ⟨⟨i, e⟩, hx⟩
      obtain rfl | rfl : i = 0 ∨ i = 2 := (hfix _).1 hx
      · exact Quot.sound (Or.inr (hedge 0 e true))
      · refine Eq.trans (Quot.sound (b := (⟨(2, true), h2' true⟩ : S.boundary)) ?_)
          (Quot.sound (Or.inl h02))
        exact Or.inr (hedge 2 e true)
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨Quot.mk _ ⟨(0, true), h2 true⟩⟩⟩
    rintro ⟨x⟩ ⟨y⟩
    exact (hall x).trans (hall y).symm

end Published3.FlagSurfaceBoundarySanity
