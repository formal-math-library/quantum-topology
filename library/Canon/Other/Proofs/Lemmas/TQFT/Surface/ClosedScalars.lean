import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Separation
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ComponentData
import Canon.Other.Proofs.TQFT.BordismCategory

/-!
# Closed surfaces tell closed states apart

The components of a closed oriented surface have genera, which form a multiset; equivalent
surfaces have one multiset and gluing along the empty manifold adds them. So a functor into
oriented bordisms that sends each closed connected scalar of a Frobenius object to a connected
surface of that genus separates closed states, hence all words of Frobenius operations.

## Main definitions

* `Bordism.HasGenera`: the genera of the components of a closed surface.

## Main results

* `Bordism.HasGenera.unique`, `HasGenera.comp`, `hasGenera_of_connectedSpace`.
* `TQFT.exists_hasGenera_map_state`: the genera of closed states.
* `TQFT.closed_eq_of_map_state_eq`: the separation of closed states.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped MonObj ComonObj

noncomputable section

namespace Canon.Bordism

variable {W W' V : Bordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)}
  {S T : Multiset ℕ}

/-- The genera of the components of a closed surface, with their multiplicities, are `S`. -/
def HasGenera (W : Bordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
    (S : Multiset ℕ) : Prop :=
  ∃ g, W.IsComponentGenus g ∧ ∀ n, Nat.card {c // g c = n} = S.count n

/-- Equivalent closed surfaces have the same genera. -/
theorem HasGenera.unique (h : W.HasGenera S) (h' : W'.HasGenera T) (he : W.IsEquivalent W') :
    S = T := by
  obtain ⟨g, hg, hS⟩ := h
  obtain ⟨g', hg', hT⟩ := h'
  obtain ⟨e, -, -, heg⟩ := W.exists_equiv_of_isEquivalent he
  have h₁ : g ∘ e.symm = g' := IsComponentGenus.unique W' (heg g hg) hg'
  refine Multiset.ext.2 fun n ↦ ?_
  rw [← hS, ← hT, ← h₁]
  exact Nat.card_congr (e.subtypeEquiv fun c ↦ by simp)

/-- The genera of two closed surfaces glued along the empty manifold. -/
theorem HasGenera.comp (h : W.HasGenera S) (h' : V.HasGenera T) :
    (W.comp V).HasGenera (S + T) := by
  classical
  have := Fintype.ofFinite (ConnectedComponents W.carrier)
  have := Fintype.ofFinite (ConnectedComponents V.carrier)
  have := Fintype.ofFinite (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier)
  have hem : IsEmpty (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) :=
    ⟨fun s ↦ (ConnectedComponents.surjective_coe s).elim fun y _ ↦
      isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) y⟩
  obtain ⟨g, hg, hS⟩ := h
  obtain ⟨g', hg', hT⟩ := h'
  obtain ⟨G, hG, hGg⟩ := W.exists_isComponentGenus_comp V hg hg'
  have hinj : Injective (W.compComponent V) := fun z z' hz ↦
    (W.compComponent_minimal V (· = z) (fun s ↦ hem.elim s) hz rfl).symm
  have hval : ∀ z, G (W.compComponent V z) = Sum.elim g g' z := fun z ↦ by
    have e := hG (W.compComponent V z)
    have hf : (Finset.univ.filter fun z' ↦ W.compComponent V z' = W.compComponent V z) = {z} := by
      ext z'
      simp [hinj.eq_iff]
    have hs : (Finset.univ.filter fun s ↦
        W.compComponent V (.inl (W.outComponent s)) = W.compComponent V z) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun s ↦ hem.elim s
    rw [hf, hs, Finset.card_singleton, Finset.sum_singleton, Finset.card_empty] at e
    omega
  refine ⟨G, hGg, fun n ↦ ?_⟩
  rw [Multiset.count_add, ← hS, ← hT, ← Nat.card_sum]
  refine Nat.card_congr (((Equiv.ofBijective _ ⟨hinj, W.compComponent_surjective V⟩).subtypeEquiv
    (p := fun z ↦ Sum.elim g g' z = n) fun z ↦ ?_).symm.trans Equiv.subtypeSum)
  show Sum.elim g g' z = n ↔ G (W.compComponent V z) = n
  rw [hval]

/-- The genus of a connected closed surface. -/
theorem hasGenera_of_connectedSpace [ConnectedSpace W.carrier] {n : ℕ}
    (h : HasEulerChar W.carrier (2 - 2 * (n : ℤ))) : W.HasGenera {n} := by
  have : Subsingleton (ConnectedComponents W.carrier) :=
    ⟨fun a b ↦ by
      obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
      exact ConnectedComponents.coe_eq_coe'.2 (PreconnectedSpace.isPreconnected_univ
        |>.subset_connectedComponent (mem_univ b) (mem_univ a))⟩
  obtain ⟨c₀⟩ : Nonempty (ConnectedComponents W.carrier) :=
    ⟨ConnectedComponents.mk (Classical.arbitrary W.carrier)⟩
  have hem : IsEmpty (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) :=
    ⟨fun s ↦ (ConnectedComponents.surjective_coe s).elim fun y _ ↦
      isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) y⟩
  refine ⟨fun _ ↦ n, fun c ↦ ?_, fun m ↦ ?_⟩
  · rw [show (ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) = univ from
      eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _]
    simpa using h.of_homeomorph (Homeomorph.Set.univ W.carrier).symm
  · by_cases hm : n = m
    · subst hm
      rw [Multiset.count_singleton_self, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ rfl)]
      exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨c₀⟩⟩
    · rw [Multiset.count_singleton, if_neg (Ne.symm hm)]
      exact Nat.card_eq_zero.2 (Or.inl ⟨fun c ↦ hm c.2⟩)

end Canon.Bordism

namespace Canon.TQFT

open FrobeniusWord

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {A : C}
  [MonObj A] [ComonObj A]

/-- A functor into oriented bordisms that sends the closed scalar of each genus to a connected
surface of that genus sends a closed state to a surface with the genera of its components. -/
theorem exists_hasGenera_map_state (G : C ⥤ Bord 1) (e : G.obj (tensorPow A 0) ≅ 𝟙_ (Bord 1))
    (hG : ∀ g, ∃ W : Bordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1),
      Bord.homMk (X := 𝟙_ (Bord 1)) (Y := 𝟙_ (Bord 1)) W = e.inv ≫ G.map (closedAct A g 0) ≫ e.hom ∧
        ConnectedSpace W.carrier ∧ HasEulerChar W.carrier (2 - 2 * (g : ℤ)))
    (U : Invariant 0) :
    ∃ W : Bordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1),
      Bord.homMk (X := 𝟙_ (Bord 1)) (Y := 𝟙_ (Bord 1)) W = e.inv ≫ G.map (state A U) ≫ e.hom ∧
        W.HasGenera U.closed := by
  suffices ∀ (S : Multiset ℕ) (U : Invariant 0), U.closed = S →
      ∃ W : Bordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1),
        Bord.homMk (X := 𝟙_ (Bord 1)) (Y := 𝟙_ (Bord 1)) W =
            e.inv ≫ G.map (state A U) ≫ e.hom ∧ W.HasGenera S from this _ U rfl
  intro S
  induction S using Multiset.induction with
  | empty =>
    intro U hU
    refine ⟨Bord.emptyCylinder 1, ?_, fun _ ↦ 0,
      fun c ↦ (ConnectedComponents.surjective_coe c).elim fun w _ ↦
        isEmptyElim (α := (Bord.emptyCylinder 1).carrier) w, fun n ↦ ?_⟩
    · rw [state, hU, Multiset.foldr_zero, G.map_id, Category.id_comp, Iso.inv_hom_id]
      rfl
    · have : IsEmpty (ConnectedComponents (Bord.emptyCylinder 1).carrier) :=
        ⟨fun c ↦ (ConnectedComponents.surjective_coe c).elim fun w _ ↦
          isEmptyElim (α := (Bord.emptyCylinder 1).carrier) w⟩
      rw [Multiset.count_zero]
      exact Nat.card_eq_zero.2 (Or.inl inferInstance)
  | cons g S ih =>
    intro U hU
    obtain ⟨V, hV, hVS⟩ := ih { U with closed := S } rfl
    obtain ⟨N, hN, hNc, hNχ⟩ := hG g
    have hUe : U = ({ U with closed := S } : Invariant 0).addClosed g := by
      ext1 <;> first | exact hU | rfl
    refine ⟨V.comp N, ?_, by
      have := hVS.comp (Bordism.hasGenera_of_connectedSpace hNχ)
      rwa [add_comm, Multiset.singleton_add] at this⟩
    rw [← Bord.homMk_comp, hV, hN,
      show state A U = _ from (congrArg (state A) hUe).trans (state_addClosed A g _), G.map_comp]
    exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).trans
      (congrArg (e.inv ≫ ·) ((congrArg _ (e.hom_inv_id_assoc _)).trans
        (Category.assoc _ _ _).symm))

/-- A functor into oriented bordisms that sends the closed scalar of each genus to a connected
surface of that genus separates closed states. -/
theorem closed_eq_of_map_state_eq (G : C ⥤ Bord 1) (e : G.obj (tensorPow A 0) ≅ 𝟙_ (Bord 1))
    (hG : ∀ g, ∃ W : Bordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1),
      Bord.homMk (X := 𝟙_ (Bord 1)) (Y := 𝟙_ (Bord 1)) W = e.inv ≫ G.map (closedAct A g 0) ≫ e.hom ∧
        ConnectedSpace W.carrier ∧ HasEulerChar W.carrier (2 - 2 * (g : ℤ)))
    (U U' : Invariant 0) (h : G.map (state A U) = G.map (state A U')) : U.closed = U'.closed := by
  obtain ⟨W, hW, hS⟩ := exists_hasGenera_map_state G e hG U
  obtain ⟨W', hW', hS'⟩ := exists_hasGenera_map_state G e hG U'
  exact hS.unique hS' (Bord.homMk_eq_iff.1 (hW.trans (h ▸ hW'.symm)))

end Canon.TQFT
