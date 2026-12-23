import Canon.Combinatorics.Young.Diagram
import Canon.Lemmas.Young.Count
import Canon.Lemmas.Young.StandardSwap
import Canon.Published.Young.StandardTableau
import Canon.Published2.HeckeSeminormal.StandardTableau
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for standard Young tableaux

Standard tableaux are the fillings of the cells of a Young diagram with the numbers `0, …, n - 1`
that grow along rows and down columns.  They are the tableaux `StandardYoungTableau` of the library,
which extend Mathlib's semistandard tableaux, and the tableaux `Published.Young.StandardTableau`,
which are defined for all finite sets of cells.
-/

namespace Published2.HeckeSeminormal.StandardTableauSanity

open YoungDiagram

variable {n : ℕ} {μ : YoungDiagram}

/-- A sequence of cells comes from a standard tableau exactly when it lists every cell of the
diagram once and the places in the sequence grow along rows and down columns. -/
theorem exists_box_eq_iff (b : Fin n → ℕ × ℕ) :
    (∃ T : StandardTableau n μ, T.1.box = b) ↔
      Function.Injective b ∧ Set.range b = μ.cells ∧
        (∀ i j, (b i).1 = (b j).1 → (b i).2 < (b j).2 → i < j) ∧
        ∀ i j, (b i).2 = (b j).2 → (b i).1 < (b j).1 → i < j := by
  constructor
  · rintro ⟨⟨T, rfl⟩, rfl⟩
    refine ⟨T.isStdSeq.1, ?_, fun i j h1 h2 => ?_, fun i j h1 h2 => ?_⟩
    · ext x
      exact (Std.mem_shape (T := T)).symm
    · refine lt_of_le_of_ne (T.le_of_box_le ⟨h1.le, h2.le⟩) ?_
      rintro rfl
      exact lt_irrefl _ h2
    · refine lt_of_le_of_ne (T.le_of_box_le ⟨h2.le, h1.le⟩) ?_
      rintro rfl
      exact lt_irrefl _ h2
  · rintro ⟨hb, hμ, hrow, hcol⟩
    have hmem (x : ℕ × ℕ) : x ∈ μ ↔ ∃ j, b j = x := by
      rw [← mem_cells, ← Finset.mem_coe, ← hμ]
      rfl
    have hstd : IsStdSeq b := by
      refine ⟨hb, fun j hj => ?_, fun j hj => ?_⟩
      · obtain ⟨i, hi⟩ := (hmem ((b j).1 - 1, (b j).2)).1
          (μ.up_left_mem (Nat.sub_le _ _) le_rfl ((hmem (b j)).2 ⟨j, rfl⟩))
        exact ⟨i, hcol i j (by rw [hi]) (by rw [hi]; exact Nat.sub_lt hj one_pos), hi⟩
      · obtain ⟨i, hi⟩ := (hmem ((b j).1, (b j).2 - 1)).1
          (μ.up_left_mem le_rfl (Nat.sub_le _ _) ((hmem (b j)).2 ⟨j, rfl⟩))
        exact ⟨i, hrow i j (by rw [hi]) (by rw [hi]; exact Nat.sub_lt hj one_pos), hi⟩
    refine ⟨⟨⟨b, hstd⟩, YoungDiagram.ext (Finset.ext fun x => ?_)⟩, rfl⟩
    exact Std.mem_shape.trans (hmem x).symm

/-- There are no standard tableaux with the wrong number of cells. -/
theorem isEmpty_of_card_ne (h : μ.card ≠ n) : IsEmpty (StandardTableau n μ) :=
  ⟨fun T => h (T.2 ▸ T.1.card_shape)⟩

/-- A diagram with rows of two cells and of one cell has two standard tableaux: the number `0` is
in the corner, and `1` is to the right of it or below it. -/
theorem exists_box_eq_iff_of_hook (hμ : μ.cells = {(0, 0), (0, 1), (1, 0)}) (b : Fin 3 → ℕ × ℕ) :
    (∃ T : StandardTableau 3 μ, T.1.box = b) ↔
      b = ![(0, 0), (0, 1), (1, 0)] ∨ b = ![(0, 0), (1, 0), (0, 1)] := by
  rw [exists_box_eq_iff, hμ]
  constructor
  · rintro ⟨hb, hr, hrow, hcol⟩
    have h (i : Fin 3) : b i = (0, 0) ∨ b i = (0, 1) ∨ b i = (1, 0) := by
      have : b i ∈ Set.range b := ⟨i, rfl⟩
      rw [hr] at this
      simpa using this
    have h01 := hb.ne (by decide : (0 : Fin 3) ≠ 1)
    have h02 := hb.ne (by decide : (0 : Fin 3) ≠ 2)
    have h12 := hb.ne (by decide : (1 : Fin 3) ≠ 2)
    have r10 := hrow 1 0
    have r20 := hrow 2 0
    have c10 := hcol 1 0
    have c20 := hcol 2 0
    rcases h 0 with h0 | h0 | h0 <;> rcases h 1 with h1 | h1 | h1 <;>
      rcases h 2 with h2 | h2 | h2 <;> simp [h0, h1, h2] at h01 h02 h12 r10 r20 c10 c20
    · exact Or.inl (funext fun i => by fin_cases i <;> assumption)
    · exact Or.inr (funext fun i => by fin_cases i <;> assumption)
  · rintro (rfl | rfl)
    all_goals
      refine ⟨by decide, ?_, by decide, by decide⟩
      ext x
      simp
      tauto

/-- **The tableaux of the library**, which extend Mathlib's semistandard tableaux, are the same: the
`j`-th cell of the sequence, counted from `0`, has the entry `j + 1`. -/
theorem exists_equiv_standardYoungTableau (μ : YoungDiagram) :
    ∃ e : StandardTableau μ.card μ ≃ StandardYoungTableau μ,
      ∀ T j, (e T).entry (T.1.box j).1 (T.1.box j).2 = j + 1 := by
  have hmem (T : StandardTableau μ.card μ) (x : ℕ × ℕ) : x ∈ μ ↔ ∃ j, T.1.box j = x := by
    rw [← Std.mem_shape, T.2]
  have hf (T : StandardTableau μ.card μ) : ∃ S : StandardYoungTableau μ,
      ∀ j, S.entry (T.1.box j).1 (T.1.box j).2 = j + 1 := by
    classical
    let g (x : ℕ × ℕ) : ℕ := if h : ∃ j, T.1.box j = x then h.choose + 1 else 0
    have hg (j : Fin μ.card) : g (T.1.box j) = j + 1 := by
      have h : ∃ i, T.1.box i = T.1.box j := ⟨j, rfl⟩
      rw [show g (T.1.box j) = _ from dif_pos h, T.1.isStdSeq.1 h.choose_spec]
    refine ⟨⟨⟨fun i j => g (i, j), fun {i j₁ j₂} hj h => ?_, fun {i₁ i₂ j} hi h => ?_,
      fun {i j} h => dif_neg fun h' => h ((hmem T _).2 h')⟩, fun x hx => ?_, fun x hx y hy h => ?_,
      fun m hm => ?_⟩, hg⟩
    · obtain ⟨b, hb⟩ := (hmem T _).1 h
      obtain ⟨a, ha⟩ := (hmem T _).1 (μ.up_left_mem le_rfl hj.le h)
      rw [← ha, ← hb, hg, hg]
      exact Nat.succ_le_succ (T.1.le_of_box_le (by rw [ha, hb]; exact ⟨le_rfl, hj.le⟩))
    · obtain ⟨b, hb⟩ := (hmem T _).1 h
      obtain ⟨a, ha⟩ := (hmem T _).1 (μ.up_left_mem hi.le le_rfl h)
      rw [← ha, ← hb, hg, hg]
      refine Nat.succ_lt_succ (lt_of_le_of_ne
        (T.1.le_of_box_le (by rw [ha, hb]; exact ⟨hi.le, le_rfl⟩)) fun e => hi.ne ?_)
      have := congrArg T.1.box (Fin.ext e)
      rw [ha, hb] at this
      exact congrArg Prod.fst this
    · obtain ⟨j, rfl⟩ := (hmem T x).1 hx
      change g _ ∈ _
      rw [hg]
      exact ⟨Nat.le_add_left _ _, j.isLt⟩
    · obtain ⟨i, rfl⟩ := (hmem T x).1 hx
      obtain ⟨j, rfl⟩ := (hmem T y).1 hy
      have h' : g (T.1.box i) = g (T.1.box j) := h
      rw [hg, hg, add_left_inj] at h'
      rw [Fin.ext h']
    · refine ⟨T.1.box ⟨m - 1, ?_⟩, (hmem T _).2 ⟨_, rfl⟩, (hg _).trans (Nat.sub_add_cancel hm.1)⟩
      exact (Nat.sub_lt hm.1 one_pos).trans_le hm.2
  choose f hf using hf
  refine ⟨Equiv.ofBijective f ⟨fun T T' h => ?_, fun S => ?_⟩, hf⟩
  · refine Subtype.ext (Std.ext fun j => (f T).bijOn'.injOn ((hmem T _).2 ⟨j, rfl⟩)
      ((hmem T' _).2 ⟨j, rfl⟩) ((hf T j).trans ?_))
    rw [h]
    exact (hf T' j).symm
  · have h (j : Fin μ.card) : ∃ x ∈ μ, S.entry x.1 x.2 = j + 1 :=
      S.bijOn'.surjOn ⟨Nat.le_add_left _ _, j.isLt⟩
    choose b hb hbj using h
    have hinv (x : ℕ × ℕ) (hx : x ∈ μ) : ∃ j, b j = x := by
      have h1 := S.bijOn'.mapsTo hx
      refine ⟨⟨S.entry x.1 x.2 - 1, (Nat.sub_lt h1.1 one_pos).trans_le h1.2⟩,
        S.bijOn'.injOn (hb _) hx ((hbj _).trans (Nat.sub_add_cancel h1.1))⟩
    have hlt {i j : Fin μ.card} (h : S.entry (b i).1 (b i).2 ≤ S.entry (b j).1 (b j).2) : i ≤ j := by
      rw [hbj, hbj] at h
      exact Nat.le_of_succ_le_succ h
    have hrow (i j) (h : (b i).1 = (b j).1) (h' : (b i).2 < (b j).2) : i < j := by
      refine lt_of_le_of_ne (hlt ?_) fun e => h'.ne (by rw [e])
      rw [h]
      exact S.row_weak' h' (hb j)
    have hcol (i j) (h : (b i).2 = (b j).2) (h' : (b i).1 < (b j).1) : i < j := by
      refine lt_of_le_of_ne (hlt ?_) fun e => h'.ne (by rw [e])
      rw [h]
      exact (S.col_strict' h' (hb j)).le
    obtain ⟨T, hT⟩ := (exists_box_eq_iff (μ := μ) b).2
      ⟨fun i j h => le_antisymm (hlt (by rw [h])) (hlt (by rw [h])),
        Set.ext fun x => ⟨fun ⟨j, hj⟩ => hj ▸ hb j, hinv x⟩, hrow, hcol⟩
    have hS (i j : ℕ) : (f T).entry i j = S.entry i j := by
      by_cases hx : (i, j) ∈ μ
      · obtain ⟨k, hk⟩ := hinv _ hx
        have h1 := hf T k
        have h2 := hbj k
        rw [hT, hk] at h1
        rw [hk] at h2
        exact h1.trans h2.symm
      · exact ((f T).zeros' hx).trans (S.zeros' hx).symm
    refine ⟨T, ?_⟩
    have h' : (f T).toSemistandardYoungTableau = S.toSemistandardYoungTableau :=
      SemistandardYoungTableau.ext hS
    cases h1 : f T
    cases S
    rw [h1] at h'
    congr

/-- The standard tableaux are those of `Published.Young.StandardTableau` for the cells of the
diagram. -/
theorem exists_equiv_standardTableau (n : ℕ) (μ : YoungDiagram) :
    ∃ e : Published.Young.StandardTableau μ.cells n ≃ StandardTableau n μ,
      ∀ T j, (e T).1.box j = T.1.symm j := by
  have hf (T : Published.Young.StandardTableau μ.cells n) :
      ∃ V : StandardTableau n μ, V.1.box = fun j => (T.1.symm j : ℕ × ℕ) := by
    refine (exists_box_eq_iff _).2
      ⟨Subtype.val_injective.comp T.1.symm.injective, ?_, fun i j h h' => ?_, fun i j h h' => ?_⟩
    · rw [← Function.comp_def, Set.range_comp, T.1.symm.surjective.range_eq, Set.image_univ,
        Subtype.range_coe]
    · simpa using T.2.1 _ _ h h'
    · simpa using T.2.2 _ _ h h'
  choose f hf using hf
  refine ⟨Equiv.ofBijective f ⟨fun T T' h => ?_, fun V => ?_⟩, fun T j => congrFun (hf T) j⟩
  · refine Subtype.ext (Equiv.symm_bijective.injective (Equiv.ext fun j => Subtype.ext ?_))
    rw [← congrFun (hf T) j, ← congrFun (hf T') j, h]
  · obtain ⟨hV, hr, hrow, hcol⟩ := (exists_box_eq_iff V.1.box).1 ⟨V, rfl⟩
    let t : Fin n ≃ μ.cells := Equiv.ofBijective (fun j => ⟨V.1.box j, hr.subset ⟨j, rfl⟩⟩)
      ⟨fun i j h => hV (congrArg Subtype.val h), fun c => by
        obtain ⟨j, hj⟩ := hr.superset c.2
        exact ⟨j, Subtype.ext hj⟩⟩
    have ht (c : μ.cells) : V.1.box (t.symm c) = c := congrArg Subtype.val (t.apply_symm_apply c)
    refine ⟨⟨t.symm, fun c d h h' => hrow _ _ (by rwa [ht, ht]) (by rwa [ht, ht]),
      fun c d h h' => hcol _ _ (by rwa [ht, ht]) (by rwa [ht, ht])⟩, ?_⟩
    exact Subtype.ext (Std.ext fun j => congrFun (hf _) j)

end Published2.HeckeSeminormal.StandardTableauSanity
