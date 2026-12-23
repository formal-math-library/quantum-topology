import Canon.Published3.InfinityCat.MultiSimplexMaps
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.MorphismProperty.Factorization
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Tests for inert, active and cellular maps of multi-simplices

Each of the three classes contains the identities and is closed under composition.  Every map
is an active map followed by an inert one, and a map that is both is an isomorphism.  The inert
maps are the ones whose components are injective with an interval as image, the cellular maps
the ones whose components have an interval as image.  There is exactly one active map from
`([1], …, [1])` to a multi-simplex.  The faces and degeneracies of small simplices tell the
classes apart, and a pair of maps has to satisfy each condition in both directions.
-/

namespace Published3.MultiSimplexSanity

open CategoryTheory Simplicial MultiSimplex

variable {n : ℕ} {I J K : Fin n → SimplexCategory}

/-! ### Images -/

/-- The image of a monotone map between finite ordinals is an interval exactly when consecutive
elements are sent to equal or consecutive elements. -/
theorem ordConnected_range_iff {a b : SimplexCategory} (f : a ⟶ b) :
    (Set.range f.toOrderHom).OrdConnected ↔
      ∀ i : Fin a.len, (f.toOrderHom i.succ : ℕ) ≤ (f.toOrderHom i.castSucc : ℕ) + 1 := by
  constructor
  · intro h i
    by_contra hi
    have hb : (f.toOrderHom i.castSucc : ℕ) + 1 < b.len + 1 :=
      (not_le.1 hi).trans (f.toOrderHom i.succ).isLt
    obtain ⟨j, hj⟩ := h.out ⟨i.castSucc, rfl⟩ ⟨i.succ, rfl⟩
      (show (⟨(f.toOrderHom i.castSucc : ℕ) + 1, hb⟩ : Fin (b.len + 1)) ∈ _ from
        ⟨Fin.le_def.2 (Nat.le_succ _), Fin.le_def.2 (not_le.1 hi).le⟩)
    have hj' : (f.toOrderHom j : ℕ) = (f.toOrderHom i.castSucc : ℕ) + 1 := congrArg Fin.val hj
    rcases Nat.lt_or_ge (i : ℕ) j with hij | hij
    · have := Fin.le_def.1 (f.toOrderHom.monotone (Fin.le_def.2 (show (i.succ : ℕ) ≤ j by simpa)))
      omega
    · have := Fin.le_def.1 (f.toOrderHom.monotone
        (Fin.le_def.2 (show (j : ℕ) ≤ i.castSucc by simpa)))
      omega
  · intro h
    have key : ∀ s : Fin (b.len + 1), f.toOrderHom 0 ≤ s →
        ∀ k : Fin (a.len + 1), s ≤ f.toOrderHom k → ∃ j, f.toOrderHom j = s := by
      intro s h0 k
      induction k using Fin.induction with
      | zero => exact fun hk => ⟨0, le_antisymm h0 hk⟩
      | succ k ih =>
        intro hk
        by_cases hs : s ≤ f.toOrderHom k.castSucc
        · exact ih hs
        · refine ⟨k.succ, le_antisymm ?_ hk⟩
          have := h k
          rw [not_le, Fin.lt_def] at hs
          rw [Fin.le_def]
          omega
    refine ⟨?_⟩
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ s ⟨hx, hy⟩
    exact key s ((f.toOrderHom.monotone (Fin.zero_le x)).trans hx) y hy

/-- Property. A map is cellular exactly when the image of each of its components is an interval:
it leaves out no vertex between two of its values. -/
theorem cellular_iff (f : I ⟶ J) :
    cellular n f ↔ ∀ k, (Set.range (f k).toOrderHom).OrdConnected :=
  forall_congr' fun k => (ordConnected_range_iff (f k)).symm

/-- Property. A map is inert exactly when each of its components is injective and has an
interval as image. -/
theorem inert_iff (f : I ⟶ J) :
    inert n f ↔ ∀ k, Function.Injective (f k).toOrderHom ∧
      (Set.range (f k).toOrderHom).OrdConnected := by
  refine forall_congr' fun k => ?_
  rw [ordConnected_range_iff]
  constructor
  · intro h
    refine ⟨fun i j hij => Fin.ext ?_, fun i => ?_⟩
    · have h1 := h i
      have h2 := h j
      rw [hij] at h1
      omega
    · have h1 := h i.succ
      have h2 := h i.castSucc
      simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
      omega
  · rintro ⟨hi, hc⟩ i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h1 := hc i
      have h2 : (f k).toOrderHom i.castSucc < (f k).toOrderHom i.succ :=
        ((f k).toOrderHom.monotone (Fin.castSucc_lt_succ).le).lt_of_ne
          fun h => (Fin.castSucc_lt_succ (i := i)).ne (hi h)
      rw [Fin.lt_def] at h2
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      omega

/-- Property. Every inert map is cellular. -/
theorem inert_le_cellular (n : ℕ) : inert n ≤ cellular n :=
  fun _ _ f hf => (cellular_iff f).2 fun k => ((inert_iff f).1 hf k).2

/-! ### Composition and factorisation -/

/-- Property. The inert maps contain the identities and are closed under composition. -/
theorem isMultiplicative_inert (n : ℕ) : (inert n).IsMultiplicative where
  id_mem _ _ _ := (Nat.zero_add _).symm
  comp_mem f g hf hg k i := by
    change ((g k).toOrderHom ((f k).toOrderHom i) : ℕ) =
      ((g k).toOrderHom ((f k).toOrderHom 0) : ℕ) + i
    rw [hg k, hg k ((f k).toOrderHom 0), hf k i, Nat.add_assoc]

/-- Property. The active maps contain the identities and are closed under composition. -/
theorem isMultiplicative_active (n : ℕ) : (active n).IsMultiplicative where
  id_mem _ _ := ⟨rfl, rfl⟩
  comp_mem f g hf hg k := by
    refine ⟨?_, ?_⟩
    · change (g k).toOrderHom ((f k).toOrderHom 0) = 0
      rw [(hf k).1, (hg k).1]
    · change (g k).toOrderHom ((f k).toOrderHom (Fin.last _)) = Fin.last _
      rw [(hf k).2, (hg k).2]

/-- Property. The cellular maps contain the identities and are closed under composition. -/
theorem isMultiplicative_cellular (n : ℕ) : (cellular n).IsMultiplicative where
  id_mem _ _ _ := Nat.le_refl _
  comp_mem f g hf hg := (cellular_iff _).2 fun k => ⟨by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ s ⟨hx, hy⟩
    obtain ⟨t, rfl⟩ := ((cellular_iff g).1 hg k).out ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨hx, hy⟩
    rcases le_total ((f k).toOrderHom x) t with h1 | h1
    · rcases le_total t ((f k).toOrderHom y) with h2 | h2
      · obtain ⟨z, rfl⟩ := ((cellular_iff f).1 hf k).out ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨h1, h2⟩
        exact ⟨z, rfl⟩
      · exact ⟨y, le_antisymm ((g k).toOrderHom.monotone h2) hy⟩
    · exact ⟨x, le_antisymm hx ((g k).toOrderHom.monotone h1)⟩⟩

/-- Every map of the simplex category is an active map followed by an inert one: it maps onto
the interval between the images of the first and the last vertex, and that interval is included
in the target. -/
theorem exists_comp_eq {a b : SimplexCategory} (f : a ⟶ b) :
    ∃ (c : SimplexCategory) (g : a ⟶ c) (h : c ⟶ b),
      InfinityCat.IsActiveMap g ∧ InfinityCat.IsInertMap h ∧ g ≫ h = f := by
  have hmono : ∀ i : Fin (a.len + 1), (f.toOrderHom 0 : ℕ) ≤ f.toOrderHom i ∧
      (f.toOrderHom i : ℕ) ≤ f.toOrderHom (Fin.last _) := fun i =>
    ⟨Fin.le_def.1 (f.toOrderHom.monotone (Fin.zero_le i)),
      Fin.le_def.1 (f.toOrderHom.monotone (Fin.le_last i))⟩
  refine ⟨⦋(f.toOrderHom (Fin.last _) : ℕ) - (f.toOrderHom 0 : ℕ)⦌,
    SimplexCategory.mkHom ⟨fun i => ⟨(f.toOrderHom i : ℕ) - (f.toOrderHom 0 : ℕ), by
      have := hmono i
      change _ < (f.toOrderHom (Fin.last _) : ℕ) - (f.toOrderHom 0 : ℕ) + 1
      omega⟩, fun i j hij => Fin.mk_le_mk.2
        (Nat.sub_le_sub_right (Fin.le_def.1 (f.toOrderHom.monotone hij)) _)⟩,
    SimplexCategory.mkHom ⟨fun j => ⟨(f.toOrderHom 0 : ℕ) + j, by
      have hj : (j : ℕ) < (f.toOrderHom (Fin.last _) : ℕ) - (f.toOrderHom 0 : ℕ) + 1 := j.isLt
      have h1 := (f.toOrderHom (Fin.last _)).isLt
      have h2 := (hmono (Fin.last _)).1
      omega⟩, fun i j hij => Fin.mk_le_mk.2 (Nat.add_le_add_left (Fin.le_def.1 hij) _)⟩,
    ⟨Fin.ext (Nat.sub_self _), Fin.ext rfl⟩, fun j => rfl, ?_⟩
  ext i : 3
  apply Fin.ext
  have := (hmono i).1
  change (f.toOrderHom 0 : ℕ) + ((f.toOrderHom i : ℕ) - (f.toOrderHom 0 : ℕ)) = f.toOrderHom i
  omega

/-- Property. Every map of multi-simplices is an active map followed by an inert one. -/
theorem hasFactorization (n : ℕ) : (active n).HasFactorization (inert n) where
  nonempty_mapFactorizationData f := by
    choose K g h hg hh hgh using fun k => exists_comp_eq (f k)
    exact ⟨{ Z := K, i := g, p := h, fac := funext hgh, hi := hg, hp := hh }⟩

/-- Property. The maps that are both inert and active are the isomorphisms. -/
theorem inert_inf_active (n : ℕ) :
    inert n ⊓ active n = MorphismProperty.isomorphisms (Fin n → SimplexCategory) := by
  ext I J f
  rw [MorphismProperty.isomorphisms.iff, CategoryTheory.isIso_pi_iff]
  constructor
  · rintro ⟨hi, ha⟩ k
    obtain ⟨h1, h2⟩ := (inert_iff f).1 hi k
    exact SimplexCategory.isIso_of_bijective ⟨h1, fun s =>
      h2.out ⟨_, (ha k).1⟩ ⟨_, (ha k).2⟩ ⟨Fin.zero_le s, Fin.le_last s⟩⟩
  · intro h
    have hs : ∀ k, Function.Surjective (f k).toOrderHom := fun k =>
      SimplexCategory.epi_iff_surjective.1 inferInstance
    refine ⟨(inert_iff f).2 fun k => ⟨SimplexCategory.mono_iff_injective.1 inferInstance, ?_⟩,
      fun k => ⟨?_, ?_⟩⟩
    · rw [(hs k).range_eq]
      exact Set.ordConnected_univ
    · obtain ⟨i, hi⟩ := hs k 0
      exact le_antisymm (hi ▸ (f k).toOrderHom.monotone (Fin.zero_le i)) (Fin.zero_le _)
    · obtain ⟨i, hi⟩ := hs k (Fin.last _)
      exact le_antisymm (Fin.le_last _) (hi ▸ (f k).toOrderHom.monotone (Fin.le_last i))

/-- Property. There is exactly one active map from `([1], …, [1])` to a multi-simplex `I`: in
each component its image consists of the first and the last vertex. -/
theorem existsUnique_active (I : Fin n → SimplexCategory) :
    ∃! f : (fun _ => ⦋1⦌) ⟶ I, active n f := by
  refine ⟨fun k => SimplexCategory.mkHom ⟨fun i => if i = 0 then 0 else Fin.last _, ?_⟩,
    fun k => ⟨rfl, rfl⟩, fun g hg => funext fun k => ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · ext i : 3
    fin_cases i
    · exact (hg k).1
    · exact (hg k).2

/-! ### Faces and degeneracies -/

/-- The map between multi-simplices with one component given by a map of the simplex category. -/
def single {a b : SimplexCategory} (f : a ⟶ b) :
    (fun _ => a : Fin 1 → SimplexCategory) ⟶ fun _ => b :=
  fun _ => f

/-- Value. For one component the inert maps are the inclusions of intervals
`i ↦ f 0 + i`. -/
theorem inert_single_iff {a b : SimplexCategory} (f : a ⟶ b) :
    inert 1 (single f) ↔
      ∀ i : Fin (a.len + 1), (f.toOrderHom i : ℕ) = (f.toOrderHom 0 : ℕ) + i :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- Value. For one component the active maps are the maps that preserve the first and the last
vertex. -/
theorem active_single_iff {a b : SimplexCategory} (f : a ⟶ b) :
    active 1 (single f) ↔
      f.toOrderHom 0 = 0 ∧ f.toOrderHom (Fin.last _) = Fin.last _ :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- Value. For one component the cellular maps are the maps that send consecutive vertices to
equal or consecutive vertices. -/
theorem cellular_single_iff {a b : SimplexCategory} (f : a ⟶ b) :
    cellular 1 (single f) ↔
      ∀ i : Fin a.len, (f.toOrderHom i.succ : ℕ) ≤ (f.toOrderHom i.castSucc : ℕ) + 1 :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- Example. The outer faces of `[2]`, with images `{1, 2}` and `{0, 1}`, are inert. -/
theorem inert_outer :
    inert 1 (single (SimplexCategory.δ (0 : Fin 3))) ∧
      inert 1 (single (SimplexCategory.δ (2 : Fin 3))) :=
  ⟨(inert_single_iff _).2 (by decide), (inert_single_iff _).2 (by decide)⟩

/-- Non-example. The outer faces of `[2]` are not active: each of them preserves only one of the
first and the last vertex. -/
theorem not_active_outer :
    ¬ active 1 (single (SimplexCategory.δ (0 : Fin 3))) ∧
      ¬ active 1 (single (SimplexCategory.δ (2 : Fin 3))) :=
  ⟨(active_single_iff _).not.2 (by decide), (active_single_iff _).not.2 (by decide)⟩

/-- Example. The inner face of `[2]`, with image `{0, 2}`, is active. -/
theorem active_inner : active 1 (single (SimplexCategory.δ (1 : Fin 3))) :=
  (active_single_iff _).2 (by decide)

/-- Non-example. The inner face of `[2]` is neither inert nor cellular: it leaves out the vertex
between its two values. -/
theorem not_cellular_inner :
    ¬ inert 1 (single (SimplexCategory.δ (1 : Fin 3))) ∧
      ¬ cellular 1 (single (SimplexCategory.δ (1 : Fin 3))) :=
  ⟨(inert_single_iff _).not.2 (by decide), (cellular_single_iff _).not.2 (by decide)⟩

/-- Example. The degeneracy from `[1]` to `[0]` is cellular and active, and it is not inert. -/
theorem cellular_degeneracy :
    cellular 1 (single (SimplexCategory.σ (0 : Fin 1))) ∧
      active 1 (single (SimplexCategory.σ (0 : Fin 1))) ∧
        ¬ inert 1 (single (SimplexCategory.σ (0 : Fin 1))) :=
  ⟨(cellular_single_iff _).2 (by decide), (active_single_iff _).2 (by decide),
    (inert_single_iff _).not.2 (by decide)⟩

/-- Non-example. The map from `([1], [1])` to `([2], [2])` whose components are an outer and the
inner face is neither inert nor active nor cellular: each condition is asked in both
directions. -/
theorem not_inert_mixed :
    let f : (fun _ : Fin 2 => ⦋1⦌) ⟶ fun _ => ⦋2⦌ := fun k => SimplexCategory.δ k.castSucc
    ¬ inert 2 f ∧ ¬ active 2 f ∧ ¬ cellular 2 f :=
  ⟨fun h => absurd (h 1 1) (by decide), fun h => absurd (h 0).1 (by decide),
    fun h => absurd (h 1 0) (by decide)⟩

/-! ### The opposite category -/

/-- Property. In the opposite of the category of multi-simplices, the inert maps from `I` to
`([1], …, [1])` are the ones that pick out a cell of `I`: an interval between consecutive
vertices in each direction. -/
theorem inert_op_iff (f : Opposite.op I ⟶ Opposite.op fun _ => ⦋1⦌) :
    (inert n).op f ↔
      ∃ c : ∀ k, Fin (I k).len, f.unop = fun k => SimplexCategory.mkOfSucc (c k) := by
  constructor
  · intro h
    have h1 : ∀ k, ((f.unop k).toOrderHom 1 : ℕ) = ((f.unop k).toOrderHom 0 : ℕ) + 1 :=
      fun k => h k 1
    refine ⟨fun k => ⟨(f.unop k).toOrderHom 0, ?_⟩, funext fun k => ?_⟩
    · have := ((f.unop k).toOrderHom 1).isLt
      rw [h1] at this
      exact Nat.lt_of_succ_lt_succ this
    · ext i : 3
      fin_cases i
      · exact Fin.ext rfl
      · exact Fin.ext (h1 k)
  · rintro ⟨c, hc⟩ k i
    change ((f.unop k).toOrderHom i : ℕ) = ((f.unop k).toOrderHom 0 : ℕ) + i
    rw [hc]
    fin_cases i <;> rfl

end Published3.MultiSimplexSanity
