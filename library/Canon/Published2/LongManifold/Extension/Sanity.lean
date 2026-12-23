import Canon.Lemmas.CobordismProgram.CapModel
import Canon.Published2.LongManifold.Extension

/-!
# Tests for the long manifold of a morphism of the cobordism category

The long manifold of a morphism is straight at its two cuts, it is the product with the incoming
manifold before them, with the outgoing one after them, and the given bordism between them, so that
it determines the morphism.  The long manifold of a composite agrees with those of the factors on
the two sides of the middle cut, and the construction commutes with pullbacks.  The long manifold
of an arc from the empty manifold to two points is empty at early times and consists of two lines
at late times.
-/

namespace Published2.LongManifold.ExtensionSanity

open Bundle CategoryTheory CobordismProgram HigherBord

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d l m : ℕ} {A B C : CobObj F E d l}

/-- The cuts are the numbers of the two objects. -/
theorem cut_ofHom (f : A ⟶ B) : (ofHom f).cut 0 = A.time ∧ (ofHom f).cut 1 = B.time := by
  cases f <;> exact ⟨rfl, rfl⟩

/-- The long manifold of an identity is the product with the line. -/
theorem graph_ofHom_id (A : CobObj F E d l) : (ofHom (𝟙 A)).graph = A.cylinder :=
  rfl

/-- Before the first cut the long manifold is the product with the incoming manifold. -/
theorem mem_ofHom_of_le (f : A ⟶ B) {z : GraphInf F E 1 l}
    (hz : graphTime z ≤ A.time (graphParam z)) : z ∈ (ofHom f).graph ↔ z ∈ A.cylinder := by
  cases f with
  | id => exact Iff.rfl
  | bordism W => exact mem_withCylinders_of_le W hz

/-- After the last cut the long manifold is the product with the outgoing manifold. -/
theorem mem_ofHom_of_ge (f : A ⟶ B) {z : GraphInf F E 1 l}
    (hz : B.time (graphParam z) ≤ graphTime z) : z ∈ (ofHom f).graph ↔ z ∈ B.cylinder := by
  cases f with
  | id => exact Iff.rfl
  | bordism W => exact mem_withCylinders_of_ge W hz

/-- Between the cuts the long manifold is the given bordism. -/
theorem mem_ofHom_bordism (W : Bordism A B) {z : GraphInf F E 1 l}
    (hA : A.time (graphParam z) ≤ graphTime z) (hB : graphTime z ≤ B.time (graphParam z)) :
    z ∈ (ofHom (.bordism W)).graph ↔ z ∈ W.graph :=
  mem_withCylinders_iff W hA hB

/-- The long manifold determines the morphism. -/
theorem ofHom_injective : Function.Injective fun f : A ⟶ B => ofHom f := by
  intro f g h
  cases f with
  | id =>
    cases g with
    | id => rfl
    | bordism W => exact absurd (W.time_lt (ExtSimplex.vertex 0)) (lt_irrefl _)
  | bordism W =>
    cases g with
    | id => exact absurd (W.time_lt (ExtSimplex.vertex 0)) (lt_irrefl _)
    | bordism W' =>
      have hg : (ofHom (.bordism W)).graph = (ofHom (.bordism W')).graph :=
        congrArg LongCuts.graph h
      refine congrArg CobHom.bordism (Bordism.ext (Set.ext fun z => ?_))
      constructor
      · intro hz
        have h₁ := W.time_le_graphTime z hz
        have h₂ := W.graphTime_le_time z hz
        exact (mem_ofHom_bordism W' h₁ h₂).1 (hg ▸ (mem_ofHom_bordism W h₁ h₂).2 hz)
      · intro hz
        have h₁ := W'.time_le_graphTime z hz
        have h₂ := W'.graphTime_le_time z hz
        exact (mem_ofHom_bordism W h₁ h₂).1 (hg ▸ (mem_ofHom_bordism W' h₁ h₂).2 hz)

/-- The long manifold of a morphism is straight at its two cuts. -/
theorem isStraight_ofHom (f : A ⟶ B) : (ofHom f).IsStraight := by
  cases f with
  | id =>
    exact fun _ => ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun z hz _ c _ =>
      A.translate_mem c z hz⟩
  | bordism W =>
    obtain ⟨ε, hε, hpos, hl⟩ := W.collar_left
    obtain ⟨ε', hε', hpos', hr⟩ := W.collar_right
    have hAB := B.continuous_time.sub A.continuous_time
    have hm : ∀ s, 0 < B.time s - A.time s := fun s => sub_pos.2 (W.time_lt s)
    refine Fin.forall_fin_two.2 ⟨⟨fun s => min (ε s) (B.time s - A.time s), hε.min hAB,
      fun s => lt_min (hpos s) (hm s), fun z hz hza c hzc => ?_⟩,
      ⟨fun s => min (ε' s) (B.time s - A.time s), hε'.min hAB,
      fun s => lt_min (hpos' s) (hm s), fun z hz hza c hzc => ?_⟩⟩
    · have key : ∀ w : GraphInf F E 1 l, |graphTime w - A.time (graphParam w)| <
          min (ε (graphParam w)) (B.time (graphParam w) - A.time (graphParam w)) →
            (w ∈ withCylinders A B W.graph ↔ w ∈ A.cylinder) := fun w hw => by
        obtain ⟨h₁, h₂⟩ := lt_min_iff.1 ((le_abs_self _).trans_lt hw)
        rcases le_total (graphTime w) (A.time (graphParam w)) with h | h
        · exact mem_withCylinders_of_le W h
        · exact (mem_withCylinders_iff W h (by linarith)).trans (hl w h (by linarith))
      refine (key (graphTranslate c z) ?_).2 (A.translate_mem c z ((key z hza).1 hz))
      exact hzc
    · have key : ∀ w : GraphInf F E 1 l, |graphTime w - B.time (graphParam w)| <
          min (ε' (graphParam w)) (B.time (graphParam w) - A.time (graphParam w)) →
            (w ∈ withCylinders A B W.graph ↔ w ∈ B.cylinder) := fun w hw => by
        obtain ⟨h₁, h₂⟩ := lt_min_iff.1 ((neg_le_abs _).trans_lt hw)
        rcases le_total (graphTime w) (B.time (graphParam w)) with h | h
        · exact (mem_withCylinders_iff W (by linarith) h).trans (hr w h (by linarith))
        · exact mem_withCylinders_of_ge W h
      refine (key (graphTranslate c z) ?_).2 (B.translate_mem c z ((key z hza).1 hz))
      exact hzc

/-- Up to the middle cut the long manifold of a composite is that of the first morphism. -/
theorem mem_ofHom_comp_of_le (f : A ⟶ B) (g : B ⟶ C) {z : GraphInf F E 1 l}
    (hz : graphTime z ≤ B.time (graphParam z)) :
    z ∈ (ofHom (f ≫ g)).graph ↔ z ∈ (ofHom f).graph := by
  cases f with
  | id => exact mem_ofHom_of_le g hz
  | bordism W =>
    cases g with
    | id => exact Iff.rfl
    | bordism W' =>
      rcases le_total (graphTime z) (A.time (graphParam z)) with h | h
      · exact (mem_withCylinders_of_le _ h).trans (mem_withCylinders_of_le W h).symm
      · refine (mem_withCylinders_iff (W.comp W') h (hz.trans (W'.time_lt _).le)).trans
          (Iff.trans ⟨?_, .inl⟩ (mem_withCylinders_iff W h hz).symm)
        rintro (hw | hw)
        · exact hw
        · have ht := hz.antisymm (W'.time_le_graphTime z hw)
          exact (mem_withCylinders_iff W h hz).1 ((mem_withCylinders_of_ge W ht.ge).2
            ((mem_withCylinders_of_le W' ht.le).1 (.inl (.inr hw))))

/-- The construction commutes with pullbacks along maps of extended simplices. -/
theorem ofHom_pullback (φ : Fin (m + 1) → Fin (l + 1)) (f : A ⟶ B) :
    ofHom (CobHom.pullback φ f) = (ofHom f).spatial φ := by
  cases f with
  | id => rfl
  | bordism W => exact LongCuts.ext rfl (funext₂ fun i s => by fin_cases i <;> rfl)

/-- The framed bordisms of dimension one are parts of their long manifolds. -/
theorem mem_ofHom_framed :
    ∀ (A B : CobObj (Fin 1 → ℝ) (Bundle.Trivial PUnit.{1} (Fin 1 → ℝ)) 1 0) (W : Bordism A B),
      ∀ z ∈ W.graph, z ∈ (ofHom (.bordism W)).graph :=
  fun _ _ _ _ hz => .inl (.inr hz)

/-- The second cut of the long manifold of a framed bordism of dimension one is at its outgoing
end. -/
theorem cut_ofHom_framed :
    ∀ (A B : CobObj (Fin 1 → ℝ) (Bundle.Trivial PUnit.{1} (Fin 1 → ℝ)) 1 0) (W : Bordism A B),
      (ofHom (.bordism W)).cut 1 = B.time :=
  fun _ _ _ => rfl

/-- **Example**: some arc from the empty manifold to two points has a long manifold that is empty at
the times up to `0` and consists of the lines `{1} × ℝ` and `{-1} × ℝ` at the times from `1` on. -/
theorem exists_ofHom_cap :
    ∃ W : LongCuts (Fin 1 → ℝ) (Bundle.Trivial PUnit.{1} (Fin 1 → ℝ)) 1 1 0, W.graph.Nonempty ∧
      (∀ z ∈ W.graph, 0 < graphTime z) ∧ ∀ t ≥ 1, ∀ v : ℝ,
        (∃ z ∈ W.graph, graphTime z = t ∧ z.1.1.1 = extendZero 1 fun _ => v) ↔ v = 1 ∨ v = -1 := by
  obtain ⟨A, B, W, hA, hB, hA₀, hB₁, z₀, hz₀, -⟩ := exists_cap
  have h₀ : ∀ z ∈ (ofHom (.bordism W)).graph, 0 < graphTime z := fun z hz => by
    by_contra! h
    have := (mem_withCylinders_of_le W (by rwa [hA])).1 hz
    rwa [hA₀] at this
  refine ⟨ofHom (.bordism W), ⟨z₀, .inl (.inr hz₀)⟩, h₀, fun t ht v => ⟨?_, fun hv => ?_⟩⟩
  · rintro ⟨z, hz, rfl, hzv⟩
    obtain ⟨v', b, hv', h1, -⟩ := (hB₁ z).1 ((mem_withCylinders_of_ge W (by rwa [hB])).1 hz)
    have : v = v' := congrFun (extendZero_injective 1 (hzv.symm.trans h1)) 0
    rwa [this]
  · let z : GraphInf (Fin 1 → ℝ) (Bundle.Trivial PUnit.{1} (Fin 1 → ℝ)) 1 0 :=
      (((extendZero 1 fun _ => v, fun _ => t, ExtSimplex.vertex 0),
        (extendZero 1 fun _ => 0, fun _ => 0)), TotalSpace.mk PUnit.unit fun _ => 2 * v * 0)
    exact ⟨z, (mem_withCylinders_of_ge W (by rwa [hB])).2
      ((hB₁ z).2 ⟨v, 0, hv, rfl, rfl, rfl, rfl⟩), rfl, rfl⟩

end Published2.LongManifold.ExtensionSanity
