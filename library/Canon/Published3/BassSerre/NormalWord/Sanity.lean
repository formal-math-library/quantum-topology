/-
Tests for reduced and normal words in a graph of groups.
-/
import Canon.Lemmas.Links3.BassSerre.NormalForm
import Canon.Published3.BassSerre.NormalWord
import Mathlib.Algebra.Group.PUnit
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Tests for reduced and normal words in a graph of groups

* `existsUnique_normalWord`: the normal form theorem.
* `existsUnique_rep`: the step that brings a word into normal form.
* `exists_transversal`: there are coset representatives.
* `rep_eq_univ`, `rep_eq_one`: for a trivial edge group all elements are representatives, and for an
  edge group that fills the group of the vertex only `1`.
* `path_rose`: for one vertex and one loop with trivial groups the normal words are the powers of
  the loop and of its inverse.
* `prod_nil`, `prod_rose`: values.
-/

namespace Published3.BassSerre.NormalWordSanity

universe u

variable {Γ : BassSerre.GraphOfGroups.{u}}

/-- The normal form theorem: every element of the fundamental group is the value of exactly one
normal word from a given vertex to another one. -/
theorem existsUnique_normalWord {T : Set Γ.E} (hT : IsMaximalTree Γ.tail Γ.head T)
    (S : Transversal Γ) (v w : Γ.V) (g : FundamentalGroup Γ T) :
    ∃! n : NormalWord S v, endpoint v n.path = w ∧ n.prod T = g :=
  BassSerre.existsUnique_normalWord hT S v w g

/-- The step that brings a word into normal form: for an edge `y` and an element `g` of the group of
the vertex where it begins, `g g_y = s g_y h` with exactly one representative `s` and with `h` in
the image of the group of the edge. -/
theorem existsUnique_rep {T : Set Γ.E} (hT : IsMaximalTree Γ.tail Γ.head T) (S : Transversal Γ)
    (e : Γ.E) (b : Bool) (g : Γ.vertexGroup (source (e, b))) :
    ∃! s, s ∈ S.rep (e, b) ∧ ∃ c, ofVertex T _ g * stableLetter T (e, b) =
      ofVertex T _ s * stableLetter T (e, b) * ofVertex T _ (edgeHom (e, !b) c) :=
  BassSerre.existsUnique_rep hT S e b g

/-- There are coset representatives. -/
theorem exists_transversal (Γ : BassSerre.GraphOfGroups.{u}) : Nonempty (Transversal Γ) := by
  choose S hS h1 using fun d : Γ.E × Bool => (edgeHom d).range.exists_isComplement_left 1
  exact ⟨⟨S, hS, h1⟩⟩

/-- For a trivial edge group all elements are representatives. -/
theorem rep_eq_univ (S : Transversal Γ) (d : Γ.E × Bool) [Subsingleton (Γ.edgeGroup d.1)] :
    S.rep d = Set.univ := by
  have h : (edgeHom d).range = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨c, rfl⟩
    rw [Subsingleton.elim c 1, map_one]
    exact Subgroup.mem_bot.2 rfl
  have := S.isComplement d
  rwa [h, Subgroup.coe_bot, Subgroup.isComplement_singleton_right] at this

/-- For an edge group that fills the group of the vertex only `1` is a representative. -/
theorem rep_eq_one (S : Transversal Γ) (d : Γ.E × Bool) (h : Function.Surjective (edgeHom d)) :
    S.rep d = {1} := by
  have := S.isComplement d
  rw [MonoidHom.range_eq_top.2 h, Subgroup.coe_top, Subgroup.isComplement_univ_right] at this
  obtain ⟨g, hg⟩ := this
  have h1 := S.one_mem d
  rw [hg, Set.mem_singleton_iff] at h1
  rw [hg, h1]

/-- The normal words without edges are the elements of the group of the vertex. -/
theorem prod_nil (T : Set Γ.E) (S : Transversal Γ) (v : Γ.V) (g : Γ.vertexGroup v) :
    (⟨[], trivial, g⟩ : NormalWord S v).prod T = ofVertex T v g :=
  one_mul _

/-- One vertex and one loop, with trivial groups. -/
abbrev rose : BassSerre.GraphOfGroups.{0} where
  V := Unit
  E := Unit
  tail _ := ()
  head _ := ()
  nonempty := ⟨()⟩
  connected _ _ := .refl
  vertexGroup _ := Unit
  edgeGroup _ := Unit
  α _ := 1
  ω _ := 1
  α_injective _ _ _ _ := rfl
  ω_injective _ _ _ _ := rfl

/-- For one loop with trivial groups the paths of the normal words run the loop in one direction
only, any number of times. -/
theorem path_rose (S : Transversal rose)
    (l : List (Σ d : rose.E × Bool, rose.vertexGroup (source d))) :
    IsReducedPath S () l ↔ ∃ b n, l = List.replicate n ⟨((), b), ()⟩ := by
  have h1 : ∀ d, () ∈ S.rep d := S.one_mem
  constructor
  · induction l with
    | nil => exact fun _ => ⟨true, 0, rfl⟩
    | cons x l ih =>
      rintro ⟨-, -, h, hl⟩
      obtain ⟨b, _ | n, rfl⟩ := ih hl
      · exact ⟨x.1.2, 1, rfl⟩
      · refine ⟨b, n + 2, ?_⟩
        have hb : x.1.2 = b := by
          by_contra hn
          exact h ⟨((), b), ()⟩ rfl (Prod.ext rfl (Bool.eq_not.2 (Ne.symm hn))) rfl
        subst hb
        rfl
  · rintro ⟨b, n, rfl⟩
    induction n with
    | zero => trivial
    | succ n ih =>
      refine ⟨rfl, h1 _, fun y hy h => ?_, ih⟩
      cases n with
      | zero => cases hy
      | succ n =>
        cases hy
        exact absurd (congrArg Prod.snd h) (by simp)

/-- The value of a normal word for one loop with trivial groups: a power of the letter of the loop
or of its inverse. -/
theorem prod_rose {S : Transversal rose} (w : NormalWord S ()) {b : Bool} {n : ℕ}
    (h : w.path = List.replicate n ⟨((), b), ()⟩) :
    w.prod ∅ = stableLetter (Γ := rose) ∅ ((), b) ^ n := by
  have h1 : ∀ v, ofVertex (Γ := rose) ∅ v () = 1 := fun v => map_one (ofVertex (Γ := rose) ∅ v)
  simp [NormalWord.prod, h1, h]

/-- For one loop with trivial groups every element of the fundamental group has exactly one normal
form. -/
theorem bijective_rose (S : Transversal rose) :
    Function.Bijective fun w : NormalWord S () => w.prod ∅ := by
  let t := stableLetter (Γ := rose) ∅ ((), true)
  let φ : FundamentalGroup rose ∅ →* Multiplicative ℤ :=
    lift (fun _ => 1) (fun _ => .ofAdd 1) (fun _ _ => rfl) fun _ h => h.elim
  have hφ : φ t = .ofAdd 1 := lift_stableLetter (Γ := rose) ..
  have hgen : ∀ x, t ^ (φ x).toAdd = x := DFunLike.congr_fun
    (f := (zpowersHom _ t).comp φ) (g := MonoidHom.id _) (hom_ext
      (fun v g => by rw [show g = 1 from rfl, map_one, map_one, map_one])
      fun e => by simp [show stableLetter (Γ := rose) ∅ (e, true) = t from rfl, hφ])
  have hw : ∀ w : NormalWord S (), ∃ b n, w.path = List.replicate n ⟨((), b), ()⟩ ∧
      (φ (w.prod ∅)).toAdd = if b then (n : ℤ) else -n := fun w => by
    obtain ⟨b, n, h⟩ := (path_rose S _).1 w.isReducedPath
    refine ⟨b, n, h, ?_⟩
    rw [prod_rose w h]
    cases b
    · rw [stableLetter_false]
      simp [show stableLetter (Γ := rose) ∅ ((), true) = t from rfl, hφ]
    · simp [show stableLetter (Γ := rose) ∅ ((), true) = t from rfl, hφ]
  constructor
  · rintro ⟨l, hl, _⟩ ⟨l', hl', _⟩ h
    obtain ⟨b, n, hp, hn⟩ := hw ⟨l, hl, ()⟩
    obtain ⟨b', n', hp', hn'⟩ := hw ⟨l', hl', ()⟩
    have : l = l' := by
      rw [show l = _ from hp, show l' = _ from hp']
      have := hn.symm.trans ((congrArg (fun x => (φ x).toAdd) h).trans hn')
      rcases b <;> rcases b' <;> simp only [if_true, if_false, Bool.false_eq_true] at this
      · rw [show n = n' by omega]
      · rw [show n = 0 by omega, show n' = 0 by omega]
        rfl
      · rw [show n = 0 by omega, show n' = 0 by omega]
        rfl
      · rw [show n = n' by omega]
    subst this
    rfl
  · intro x
    have h : ∀ b n, ∃ w : NormalWord S (), w.path = List.replicate n ⟨((), b), ()⟩ := fun b n =>
      ⟨⟨List.replicate n ⟨((), b), ()⟩, (path_rose S _).2 ⟨b, n, rfl⟩, ()⟩, rfl⟩
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (φ x).toAdd
    · obtain ⟨w, hw⟩ := h true n
      exact ⟨w, by simp only; rw [prod_rose w hw, ← hgen x, hn]; simp [t]⟩
    · obtain ⟨w, hw⟩ := h false n
      exact ⟨w, by simp only; rw [prod_rose w hw, ← hgen x, hn, stableLetter_false]; simp [t]⟩

end Published3.BassSerre.NormalWordSanity
