/-
Tests for subtangles.
-/
import Canon.Published2.Subtangle
import Canon.Lemmas.Tangle.ClosedLink
import Canon.Lemmas.Tangle.EraseArc
import Canon.Lemmas.Tangle.FramedLinking
import Canon.Lemmas.Tangle.StrandExamples
import Canon.Tangle.StringLink

/-!
# Tests for subtangles

* Nothing changes when all components stay, and components can be deleted one after the other.
* The closed components of a subtangle form a sublink, and for a tangle in which one arc is deleted
  the library's own construction gives the same.
* The points of a subtangle are those on the chosen components, and a deleted closed component takes
  away its points and no others.
* Some strings of a string link form a string link.
* Isotopic tangles have isotopic subtangles.  In a full twist of two strands, each strand alone is
  isotopic to a straight one.
* Subtangles of a framed tangle with the blackboard framing have the blackboard framing, and closed
  components keep their self-linking numbers.
-/

namespace Published2.SubtangleSanity

open Set TangleB

variable {a c b m b' m' : ℕ}

/-- All components stay. -/
theorem subtangle_refl (T : TangleB a c) :
    subtangle T (Function.Embedding.refl _) (Function.Embedding.refl _) = T := rfl

/-- Components are deleted in two steps. -/
theorem subtangle_subtangle (T : TangleB a c) (e : Fin b ↪ Fin a) (f : Fin m ↪ Fin c)
    (e' : Fin b' ↪ Fin b) (f' : Fin m' ↪ Fin m) :
    subtangle (subtangle T e f) e' f' = subtangle T (e'.trans e) (f'.trans f) := rfl

/-- The closed components of a subtangle form a sublink of the link of closed components. -/
theorem circleLink_subtangle (T : TangleB a c) (e : Fin b ↪ Fin a) (f : Fin m ↪ Fin c) :
    (subtangle T e f).circleLink = T.circleLink.sublink f := rfl

/-- When one arc is deleted, this is the construction behind Brunnian tangles. -/
theorem subtangle_skipArc (T : TangleB a 0) (i : Fin a) :
    subtangle T ⟨skipArc i, skipArc_injective i⟩ (Function.Embedding.refl _) = T.eraseArc i :=
  ext_of rfl rfl (fun _ _ => rfl) fun j => j.elim0

/-- A point lies on a subtangle exactly when it lies on one of the chosen arcs or on one of the
chosen closed components. -/
theorem mem_carrier_subtangle (T : TangleB a c) (e : Fin b ↪ Fin a) (f : Fin m ↪ Fin c)
    (x : ℝ × ℝ × ℝ) :
    x ∈ (subtangle T e f).carrier ↔
      (∃ i ∈ range e, ∃ t ∈ Icc (0 : ℝ) 1, T.arc i t = x) ∨ ∃ j ∈ range f, ∃ t, T.circle j t = x := by
  simp only [carrier, subtangle, mem_union, mem_iUnion, mem_image, mem_range, exists_exists_eq_and]

/-- Some strings of a string link form a string link over their ends. -/
theorem isStringLink_subtangle {p : Fin a → ℝ} {T : TangleB a 0} (h : T.IsStringLink p)
    (e : Fin b ↪ Fin a) : (subtangle T e (Function.Embedding.refl _)).IsStringLink (p ∘ e) :=
  ⟨h.1, fun i => h.2 (e i)⟩

/-- Deleting the left one of three vertical strands leaves the middle one as the first and the right
one as the second strand. -/
theorem subtangle_verticalStrands :
    ∃ T : TangleB 3 0, T.IsStringLink ![1 / 4, 1 / 2, 3 / 4] ∧
      (subtangle T (Fin.succEmb 2) (Function.Embedding.refl _)).arc 0 0 = (1 / 2, 0, 1) ∧
      (subtangle T (Fin.succEmb 2) (Function.Embedding.refl _)).arc 1 0 = (3 / 4, 0, 1) := by
  have hp : Function.Injective ![(1 / 4 : ℝ), 1 / 2, 3 / 4] := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hw : ∀ i, ![(1 / 4 : ℝ), 1 / 2, 3 / 4] i ∈ Ioo (0 : ℝ) 1 := by
    intro i
    fin_cases i <;> norm_num
  refine ⟨verticalStrands 1 1 one_pos one_pos _ hp hw, ⟨rfl, fun i => ?_⟩, ?_, ?_⟩
  · rw [verticalStrands_arc, verticalStrands_arc, verticalStrands_height]
    norm_num
  · exact (verticalStrands_arc 1 1 one_pos one_pos _ hp hw 1 0).trans (by norm_num)
  · exact (verticalStrands_arc 1 1 one_pos one_pos _ hp hw 2 0).trans (by
      simp only [sub_zero, mul_one]
      rfl)

/-- When all arcs stay, the points that go are those of the deleted closed components. -/
theorem carrier_subtangle (T : TangleB a c) (f : Fin m ↪ Fin c) :
    (subtangle T (Function.Embedding.refl _) f).carrier =
      T.carrier \ ⋃ j ∈ (range f)ᶜ, range (T.circle j) := by
  ext p
  constructor
  · rintro (hp | hp)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      refine ⟨Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩), fun h => ?_⟩
      obtain ⟨j, -, s, hs⟩ := mem_iUnion₂.1 h
      exact T.arc_ne_circle i j t ht s hs.symm
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hp
      refine ⟨Or.inr (mem_iUnion.2 ⟨f j, s, rfl⟩), fun h => ?_⟩
      obtain ⟨j', hj', s', hs'⟩ := mem_iUnion₂.1 h
      obtain ⟨rfl, -⟩ := T.circle_eq_imp hs'
      exact hj' ⟨j, rfl⟩
  · rintro ⟨hp | hp, hn⟩
    · exact Or.inl hp
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hp
      by_cases hj : j ∈ range f
      · obtain ⟨j, rfl⟩ := hj
        exact Or.inr (mem_iUnion.2 ⟨j, s, rfl⟩)
      · exact (hn (mem_iUnion₂.2 ⟨j, hj, s, rfl⟩)).elim

/-- Subtangles of a tangle and of a reparametrisation of it. -/
theorem isReparam_subtangle {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)} {τ : Equiv.Perm (Fin c)}
    {φ : Fin a → ℝ → ℝ} {ψ : Fin c → ℝ → ℝ} (h : T.IsReparamVia T' σ τ φ ψ) (e : Fin b ↪ Fin a)
    (f : Fin m ↪ Fin c) :
    (subtangle T e f).IsReparam (subtangle T' (e.trans σ.toEmbedding) (f.trans τ.toEmbedding)) :=
  ⟨1, 1, fun i => φ (e i), fun j => ψ (f j), h.1, h.2.1, fun i => h.2.2.1 (e i),
    fun j => h.2.2.2 (f j)⟩

/-- Isotopic tangles have isotopic subtangles. -/
theorem fixedEndIsotopic_subtangle {T T' : TangleB a c} (h : T.FixedEndIsotopic T')
    (e : Fin b ↪ Fin a) (f : Fin m ↪ Fin c) :
    ∃ (e' : Fin b ↪ Fin a) (f' : Fin m ↪ Fin c),
      (subtangle T e f).FixedEndIsotopic (subtangle T' e' f') := by
  obtain ⟨F, hF, hE, ⟨σ, τ, φ, ψ, h0⟩, ⟨σ', τ', φ', ψ', h1⟩⟩ := h
  exact ⟨_, _, fun s => subtangle (F s) (e.trans σ.toEmbedding) (f.trans τ.toEmbedding),
    ⟨fun s => hF.1 s, fun s => hF.2.1 s, fun i => hF.2.2.1 _, fun j => hF.2.2.2 _⟩,
    fun s i => hE s _, isReparam_subtangle h0 e f, isReparam_subtangle h1 _ _⟩

/-- In a full twist of two strands, each strand alone is isotopic to a straight strand. -/
theorem fullTwist_strand (i : Fin 2) :
    (subtangle (twistedPair (2 * Real.pi) Real.sin_two_pi) ⟨skipArc i, skipArc_injective i⟩
      (Function.Embedding.refl _)).FixedEndIsotopic
    (subtangle (strands [true, true]) ⟨skipArc i, skipArc_injective i⟩
      (Function.Embedding.refl _)) := by
  rw [subtangle_skipArc, subtangle_skipArc (strands [true, true]) i]
  exact fixedEndIsotopic_eraseArc_twistedPair _ _ Real.cos_two_pi i

/-- The framing is that of the tangle: a blackboard framing stays one. -/
theorem isBlackboard_framedSubtangle {T : FramedTangleB a c} (hT : T.IsBlackboard)
    (e : Fin b ↪ Fin a) (f : Fin m ↪ Fin c) : (framedSubtangle T e f).IsBlackboard :=
  ⟨fun i => hT.1 (e i), fun j => hT.2 (f j)⟩

/-- The closed components that stay keep their self-linking numbers. -/
theorem selfLinking_framedSubtangle (T : FramedTangleB a c) (e : Fin b ↪ Fin a) (f : Fin m ↪ Fin c)
    (j : Fin m) : (framedSubtangle T e f).selfLinking j = T.selfLinking (f j) := rfl

/-- Components of a framed tangle are deleted in two steps, and nothing changes when all stay. -/
theorem framedSubtangle_framedSubtangle (T : FramedTangleB a c) (e : Fin b ↪ Fin a)
    (f : Fin m ↪ Fin c) (e' : Fin b' ↪ Fin b) (f' : Fin m' ↪ Fin m) :
    framedSubtangle T (Function.Embedding.refl _) (Function.Embedding.refl _) = T ∧
      framedSubtangle (framedSubtangle T e f) e' f' =
        framedSubtangle T (e'.trans e) (f'.trans f) := ⟨rfl, rfl⟩

end Published2.SubtangleSanity
