/-
Tests for diagonal arrangements.
-/
import Canon.Khovanov.ArcAlgebra.Closure
import Canon.Published3.Topology.DiagonalArrangement
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Tests for diagonal arrangements

A diagonal subspace is a smaller power of the space, and the diagonal subspaces form the lattice of
equivalence relations upside down.  The complement of the union of all of them but the whole power
consists of the injective families, and the union of the diagonal subspaces of all crossingless
matchings of four points is two copies of the square of the space glued along the diagonals.
-/

namespace Published3

namespace DiagonalArrangementSanity

variable {I : Type*} {X : Type*}

/-- Property. The equalities between coordinates may be given by any relation `R`: they cut out the
diagonal subspace of the equivalence relation that `R` generates. -/
theorem mem_diagonalSubspace_eqvGen (R : I → I → Prop) (x : I → X) :
    x ∈ diagonalSubspace X (Relation.EqvGen.setoid R) ↔ ∀ i j, R i j → x i = x j := by
  refine ⟨fun h i j hij => h i j (Relation.EqvGen.rel i j hij), fun h i j hij => ?_⟩
  induction hij with
  | rel i j hij => exact h i j hij
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Value. Without equalities the diagonal subspace is the whole power. -/
theorem diagonalSubspace_bot : diagonalSubspace X (⊥ : Setoid I) = Set.univ :=
  Set.eq_univ_of_forall fun x _ _ h => congrArg x h

/-- Value. If all coordinates are equal, the diagonal subspace is the small diagonal. -/
theorem diagonalSubspace_top [Nonempty I] :
    diagonalSubspace X (⊤ : Setoid I) = Set.range fun (p : X) (_ : I) => p := by
  ext x
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨fun h => ⟨x i, funext fun j => h i j trivial⟩, fun ⟨p, hp⟩ j k _ => by rw [← hp]⟩

/-- Property. The diagonal subspaces intersect in diagonal subspaces. -/
theorem diagonalSubspace_sup (r s : Setoid I) :
    diagonalSubspace X (r ⊔ s) = diagonalSubspace X r ∩ diagonalSubspace X s := by
  ext x
  rw [Setoid.sup_eq_eqvGen]
  exact (mem_diagonalSubspace_eqvGen _ x).trans
    ⟨fun h => ⟨fun i j hij => h i j (Or.inl hij), fun i j hij => h i j (Or.inr hij)⟩,
      fun h i j hij => hij.elim (h.1 i j) (h.2 i j)⟩

/-- Property. In a space with two points the diagonal subspaces are ordered as the equivalence
relations are, upside down. -/
theorem diagonalSubspace_subset_iff [Nontrivial X] (r s : Setoid I) :
    diagonalSubspace X r ⊆ diagonalSubspace X s ↔ s ≤ r := by
  refine ⟨fun h i j hij => ?_, fun h x hx i j hij => hx i j (h hij)⟩
  classical
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  have hx : (fun k => if r i k then p else q) ∈ diagonalSubspace X r := fun k l hkl => by
    have : r i k ↔ r i l := ⟨fun hk => r.trans' hk hkl, fun hl => r.trans' hl (r.symm' hkl)⟩
    simp only [this]
  have := h hx i j hij
  by_contra hn
  rw [if_pos (r.refl' i), if_neg hn] at this
  exact hpq this

section Topology

variable [TopologicalSpace X]

/-- Property. The diagonal subspace of `r` is the power of the space with one factor for every class
of `r`. -/
def homeomorphPower (r : Setoid I) : (Quotient r → X) ≃ₜ diagonalSubspace X r where
  toFun y := ⟨fun i => y (Quotient.mk r i), fun _ _ h => congrArg y (Quotient.sound h)⟩
  invFun x := Quotient.lift x.1 x.2
  left_inv y := funext fun q => Quotient.inductionOn q fun _ => rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_pi fun q => Quotient.inductionOn q fun i =>
    (continuous_apply i).comp continuous_subtype_val

/-- Property. In a Hausdorff space the diagonal subspaces are closed. -/
theorem isClosed_diagonalSubspace [T2Space X] (r : Setoid I) :
    IsClosed (diagonalSubspace X r) := by
  simp only [diagonalSubspace, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) (continuous_apply j)

end Topology

/-- Example. The union of all diagonal subspaces except the whole power is the big diagonal: its
complement is the space of the injective families, the ordered configurations. -/
theorem compl_diagonalUnion :
    (diagonalUnion X {r : Setoid I | r ≠ ⊥})ᶜ = {x | Function.Injective x} := by
  ext x
  simp only [diagonalUnion, Set.mem_compl_iff, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq]
  constructor
  · intro h i j hij
    by_contra hne
    refine h (Setoid.ker x) (fun e => hne ?_) fun _ _ h => h
    have : Setoid.ker x i j := hij
    rwa [e] at this
  · intro h r hr hx
    exact hr (le_bot_iff.1 fun i j hij => h (hx i j hij))

/-- The relation that makes the points of `T` equivalent and nothing else. -/
def collapse (T : Set I) : Setoid I where
  r i j := i = j ∨ (i ∈ T ∧ j ∈ T)
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm And.symm, fun h h' => by
    rcases h with rfl | h
    · exact h'
    · rcases h' with rfl | h'
      · exact Or.inr h
      · exact Or.inr ⟨h.1, h'.2⟩⟩

/-- Example. The `k`-equal arrangement consists of the families in which some `k` coordinates are
equal. -/
theorem kEqual (k : ℕ) (x : I → X) :
    x ∈ diagonalUnion X {r | ∃ T : Finset I, T.card = k ∧ r = collapse (T : Set I)} ↔
      ∃ T : Finset I, T.card = k ∧ ∀ i ∈ T, ∀ j ∈ T, x i = x j := by
  simp only [diagonalUnion, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, h⟩
    exact ⟨T, hT, fun i hi j hj => h i j (Or.inr ⟨hi, hj⟩)⟩
  · rintro ⟨T, hT, h⟩
    refine ⟨_, ⟨T, hT, rfl⟩, fun i j hij => ?_⟩
    rcases hij with rfl | hij
    · rfl
    · exact h i hij.1 j hij.2

/-- The relation of lying on one arc of a crossingless matching. -/
def arcRelation {n : ℕ} (a : KhovanovArc.Matching n) : Setoid (Fin (2 * n)) :=
  Relation.EqvGen.setoid fun i j => j = a.partner i

/-- Example. For the crossingless matchings of four points the union consists of the points with
`x₀ = x₁` and `x₂ = x₃` and of those with `x₀ = x₃` and `x₁ = x₂`: two copies of the square of the
space, which meet in their diagonals. -/
theorem mem_union_matchings (x : Fin (2 * 2) → X) :
    (x ∈ diagonalUnion X (Set.range (arcRelation (n := 2))) ↔
      (x 0 = x 1 ∧ x 2 = x 3) ∨ (x 0 = x 3 ∧ x 1 = x 2)) ∧
    ((∀ a : KhovanovArc.Matching 2, x ∈ diagonalSubspace X (arcRelation a)) ↔
      ∀ i, x i = x 0) := by
  have key : ∀ a : KhovanovArc.Matching 2, x ∈ diagonalSubspace X (arcRelation a) ↔
      ∀ i, x i = x (a.partner i) := fun a =>
    (mem_diagonalSubspace_eqvGen _ x).trans ⟨fun h i => h i _ rfl, fun h i j e => e ▸ h i⟩
  have hm : ∀ a : KhovanovArc.Matching 2,
      a.partner = ![1, 0, 3, 2] ∨ a.partner = ![3, 2, 1, 0] := by decide
  have h₁ : ∃ a : KhovanovArc.Matching 2, a.partner = ![1, 0, 3, 2] := by decide
  have h₂ : ∃ a : KhovanovArc.Matching 2, a.partner = ![3, 2, 1, 0] := by decide
  constructor
  · simp only [diagonalUnion, Set.mem_iUnion, Set.mem_range, exists_prop]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, h⟩
      rw [key] at h
      rcases hm a with e | e <;> rw [e] at h
      · exact Or.inl ⟨h 0, h 2⟩
      · exact Or.inr ⟨h 0, h 1⟩
    · rintro (h | h)
      · obtain ⟨a, ha⟩ := h₁
        refine ⟨_, ⟨a, rfl⟩, (key a).2 fun i => ?_⟩
        rw [ha]
        fin_cases i
        exacts [h.1, h.1.symm, h.2, h.2.symm]
      · obtain ⟨a, ha⟩ := h₂
        refine ⟨_, ⟨a, rfl⟩, (key a).2 fun i => ?_⟩
        rw [ha]
        fin_cases i
        exacts [h.1, h.2, h.2.symm, h.1.symm]
  · constructor
    · intro h
      obtain ⟨a, ha⟩ := h₁
      obtain ⟨b, hb⟩ := h₂
      have h₃ := (key a).1 (h a)
      have h₄ := (key b).1 (h b)
      rw [ha] at h₃
      rw [hb] at h₄
      have e₁ : x 1 = x 0 := h₃ 1
      have e₂ : x 2 = x 1 := h₄ 2
      have e₃ : x 3 = x 0 := h₄ 3
      intro i
      fin_cases i
      exacts [rfl, e₁, e₂.trans e₁, e₃]
    · exact fun h a => (key a).2 fun i => (h i).trans (h _).symm

end DiagonalArrangementSanity

end Published3
