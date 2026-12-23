/-
Small pure subfamilies of a family of types with unary operations.
-/
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Small.Basic
import Mathlib.Logic.Small.Set

/-!
# Small pure subfamilies

Let `E` be a family of types indexed by a small type of sorts `D`, with a small family of unary
operations between them. A subfamily `B` is *pure* when it is closed under the operations and
every countable subfamily `T` maps into `B` compatibly with the operations and fixing the
elements of `B`. Every small subfamily is contained in a small pure one: the closure under a
choice of solutions of all countable systems of equations, which is the image of a small type
of terms.

## Main results

* `BraidedDualizability.FFTEngine.exists_isPure`: a small subfamily is contained in a small
  pure one.
-/

universe v

noncomputable section

namespace BraidedDualizability.FFTEngine

variable {D : Type} {E : D → Type v} {H : D → D → Type}
  (op : ∀ d d' : D, H d d' → E d → E d')

/-- A subfamily `B` is pure: it is closed under the operations and for every countable subfamily
`T` there is an assignment of elements of `B` to elements of `T` that commutes with the
operations inside `T` and fixes the elements of `B`. -/
structure IsPure (B : Set (Σ d, E d)) : Prop where
  /-- The subfamily is closed under the operations. -/
  op_mem : ∀ {d d' : D} (h : H d d') (x : E d), ⟨d, x⟩ ∈ B → (⟨d', op d d' h x⟩ : Σ d, E d) ∈ B
  /-- Countable subfamilies map into it. -/
  exists_map : ∀ T : Set (Σ d, E d), T.Countable → ∃ m : ∀ d, E d → E d,
    (∀ d x, ⟨d, x⟩ ∈ T → (⟨d, m d x⟩ : Σ d, E d) ∈ B) ∧
    (∀ d x, ⟨d, x⟩ ∈ T → ⟨d, x⟩ ∈ B → m d x = x) ∧
    ∀ {d d' : D} (h : H d d') (x : E d), ⟨d, x⟩ ∈ T → (⟨d', op d d' h x⟩ : Σ d, E d) ∈ T →
      m d' (op d d' h x) = op d d' h (m d x)

/-- The shape of a countable system of equations: the sorts of its unknowns, which operations
carry one unknown to another, which unknowns are equal and which are given parameters. -/
def Code (D : Type) (H : D → D → Type) : Type :=
  (ℕ → Option D) × Set (ℕ × ℕ × Σ d d', H d d') × Set (ℕ × ℕ) × Set (ℕ × ℕ)

/-- A solution of a system with parameters `p`. -/
structure IsSolution (c : Code D H) (p e : ℕ → Option (Σ d, E d)) : Prop where
  /-- The unknowns have their sorts. -/
  sort : ∀ i, (e i).map Sigma.fst = c.1 i
  /-- The operations carry unknowns to unknowns. -/
  rel : ∀ i j, ∀ (d d' : D) (h : H d d'), (i, j, ⟨d, d', h⟩) ∈ c.2.1 →
    ∀ x, e i = some ⟨d, x⟩ → e j = some ⟨d', op d d' h x⟩
  /-- Equal unknowns. -/
  eq : ∀ i j, (i, j) ∈ c.2.2.1 → e i = e j
  /-- Given parameters. -/
  par : ∀ i j, (i, j) ∈ c.2.2.2 → e i = p j

open Classical in
/-- A chosen solution of a system, and nothing when there is none. -/
def solution (c : Code D H) (p : ℕ → Option (Σ d, E d)) (i : ℕ) : Option (Σ d, E d) :=
  if h : ∃ e, IsSolution op c p e then h.choose i else none

/-- Terms for the elements of the closure of a family indexed by `ι`. -/
inductive ClosureTerm (D : Type) (H : D → D → Type) (ι : Type) : Type where
  /-- An element of the family. -/
  | seed (i : ι)
  /-- No element. -/
  | none
  /-- The image of an element under an operation. -/
  | act (h : Σ d d', H d d') (t : ClosureTerm D H ι)
  /-- An unknown in the chosen solution of a system. -/
  | node (c : Code D H) (i : ℕ) (p : ℕ → ClosureTerm D H ι)

open Classical in
/-- The element given by a term. -/
def ClosureTerm.eval {ι : Type} (s : ι → Σ d, E d) : ClosureTerm D H ι → Option (Σ d, E d)
  | .seed i => some (s i)
  | .none => Option.none
  | .act h t => (ClosureTerm.eval s t).bind fun x =>
      if e : x.1 = h.1 then some ⟨h.2.1, op h.1 h.2.1 h.2.2 (e ▸ x.2)⟩ else Option.none
  | .node c i p => solution op c (fun j => ClosureTerm.eval s (p j)) i

/-- The closure of a family: the elements given by terms. -/
def closure {ι : Type} (s : ι → Σ d, E d) : Set (Σ d, E d) :=
  {x | ∃ t : ClosureTerm D H ι, ClosureTerm.eval op s t = some x}

theorem small_closure {ι : Type} (s : ι → Σ d, E d) : Small.{0} (closure op s) := by
  have hc : ∀ x : closure op s, ∃ t : ClosureTerm D H ι, ClosureTerm.eval op s t = some x.1 :=
    fun x => x.2
  choose f hf using hc
  exact small_of_injective (f := f) fun x y h =>
    Subtype.ext (Option.some_injective _ (by rw [← hf x, ← hf y, h]))

theorem seed_mem_closure {ι : Type} (s : ι → Σ d, E d) (i : ι) : s i ∈ closure op s :=
  ⟨.seed i, rfl⟩

theorem op_mem_closure {ι : Type} (s : ι → Σ d, E d) {d d' : D} (h : H d d') {x : E d}
    (hx : ⟨d, x⟩ ∈ closure op s) : (⟨d', op d d' h x⟩ : Σ d, E d) ∈ closure op s := by
  obtain ⟨t, ht⟩ := hx
  refine ⟨.act ⟨d, d', h⟩ t, ?_⟩
  simp [ClosureTerm.eval, ht]

theorem isPure_closure {ι : Type} (s : ι → Σ d, E d) : IsPure op (closure op s) := by
  classical
  refine ⟨fun h _ hx => op_mem_closure op s h hx, fun T hT => ?_⟩
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ x => x, by simp, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨e, he⟩ := hT.exists_eq_range hne
  let idx : ∀ x ∈ T, ℕ := fun x hx => (he ▸ hx : x ∈ Set.range e).choose
  have hidx : ∀ x (hx : x ∈ T), e (idx x hx) = x := fun x hx =>
    (he ▸ hx : x ∈ Set.range e).choose_spec
  have hp : ∀ j, ∃ t : ClosureTerm D H ι, ClosureTerm.eval op s t =
      if e j ∈ closure op s then some (e j) else Option.none := by
    intro j
    split_ifs with h
    · exact h
    · exact ⟨.none, rfl⟩
  choose p hp using hp
  let c : Code D H := ⟨fun i => some (e i).1,
    {q | ∃ x, e q.1 = ⟨q.2.2.1, x⟩ ∧ e q.2.1 = ⟨q.2.2.2.1, op _ _ q.2.2.2.2 x⟩},
    {q | e q.1 = e q.2}, {q | q.1 = q.2 ∧ e q.1 ∈ closure op s}⟩
  have hsol : IsSolution op c (fun j => ClosureTerm.eval op s (p j)) (fun i => some (e i)) := by
    refine ⟨fun i => rfl, ?_, fun i j h => congrArg some h, ?_⟩
    · rintro i j d d' h ⟨x, hx, hy⟩ x' hx'
      dsimp only at hx hy
      have hxx : x' = x := eq_of_heq (Sigma.mk.inj_iff.1
        ((Option.some_injective _ hx').symm.trans hx)).2
      rw [hxx, hy]
    · intro i j h
      obtain ⟨hij, h⟩ := h
      cases hij
      rw [hp, if_pos h]
  have hex : ∃ e', IsSolution op c (fun j => ClosureTerm.eval op s (p j)) e' := ⟨_, hsol⟩
  let e' := hex.choose
  have he' : IsSolution op c (fun j => ClosureTerm.eval op s (p j)) e' := hex.choose_spec
  have hmem : ∀ i x, e' i = some x → x ∈ closure op s := fun i x hx =>
    ⟨.node c i p, by rw [ClosureTerm.eval, solution, dif_pos hex]; exact hx⟩
  have hval : ∀ (d : D) (x : E d) (hx : ⟨d, x⟩ ∈ T),
      ∃ y : E d, e' (idx _ hx) = some ⟨d, y⟩ := by
    intro d x hx
    have hs := he'.sort (idx _ hx)
    rw [show c.1 (idx _ hx) = some d from by simp [c, hidx]] at hs
    obtain ⟨⟨d₁, y⟩, hy, rfl⟩ := Option.map_eq_some_iff.1 hs
    exact ⟨y, hy⟩
  choose m₀ hm₀ using hval
  refine ⟨fun d x => if hx : ⟨d, x⟩ ∈ T then m₀ d x hx else x, ?_, ?_, ?_⟩
  · intro d x hx
    simp only [dif_pos hx]
    exact hmem _ _ (hm₀ d x hx)
  · intro d x hx hB
    simp only [dif_pos hx]
    have h := he'.par (idx _ hx) (idx _ hx) ⟨rfl, by rw [hidx _ hx]; exact hB⟩
    rw [hm₀ d x hx, hp, if_pos (by rw [hidx _ hx]; exact hB), hidx _ hx] at h
    exact eq_of_heq (Sigma.mk.inj_iff.1 (Option.some_injective _ h)).2
  · intro d d' h x hx hy
    simp only [dif_pos hx, dif_pos hy]
    have h' := he'.rel (idx _ hx) (idx _ hy) d d' h ⟨x, hidx _ hx, hidx _ hy⟩ _ (hm₀ d x hx)
    rw [hm₀ _ _ hy] at h'
    exact eq_of_heq (Sigma.mk.inj_iff.1 (Option.some_injective _ h')).2

/-- A small subfamily is contained in a small pure one. -/
theorem exists_isPure (S : Set (Σ d, E d)) [Small.{0} S] :
    ∃ B : Set (Σ d, E d), S ⊆ B ∧ Small.{0} B ∧ IsPure op B := by
  let s : Shrink.{0} S → Σ d, E d := fun i => ((equivShrink S).symm i).1
  refine ⟨closure op s, fun x hx => ?_, small_closure op s, isPure_closure op s⟩
  have := seed_mem_closure op s (equivShrink S ⟨x, hx⟩)
  rwa [show s (equivShrink S ⟨x, hx⟩) = x from by simp [s]] at this

end BraidedDualizability.FFTEngine
