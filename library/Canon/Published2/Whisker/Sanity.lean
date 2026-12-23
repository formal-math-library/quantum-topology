/-
Tests for `Canon.Published2.Whisker`.
-/
import Canon.Published2.Whisker
import Canon.Topology.Homotopy.HCofibration
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.PathConnected

/-!
# Tests for the whiskered space

* Every point of the whiskered space lies in `X` or on the whisker, and these meet in one point,
  which is the base point of `X` and the end `0` of the whisker.
* A map from the whiskered space is a map from `X` with a path that starts at the image of the base
  point of `X`.
* The whiskered space is homotopy equivalent to `X`.
* Its base point is non-degenerate, whatever `X` is, and different from the base point of `X`.
-/

namespace Published2.Whisker.Sanity

open Published2.Whisker unitInterval ContinuousMap

universe u

variable (X : PointedTopCat.{u})

/-- The space `X` inside the whiskered space. -/
def incl : C(X.right, (whiskered X).right) := Whiskered.incl X.pt

/-- The whisker. -/
def whisker : C(I, (whiskered X).right) := Whiskered.whisker X.pt

/-- The whiskered space is made of `X` and the whisker. -/
theorem range_union_range : Set.range (incl X) ∪ Set.range (whisker X) = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  induction z using Quot.ind with | mk a => ?_
  exact a.casesOn (fun x => Or.inl ⟨x, rfl⟩) fun s => Or.inr ⟨s, rfl⟩

/-- The base point of `X` is the end `0` of the whisker. -/
theorem incl_pt : incl X X.pt = whisker X 0 := Quot.sound ⟨rfl, rfl⟩

/-- The base point is the end `1` of the whisker. -/
theorem whisker_one : whisker X 1 = (whiskered X).pt := rfl

variable {X}

/-- **Maps from the whiskered space.** -/
theorem existsUnique_map {Y : Type*} [TopologicalSpace Y] (f : C(X.right, Y)) (p : C(I, Y))
    (h : f X.pt = p 0) :
    ∃! g : C((whiskered X).right, Y), g.comp (incl X) = f ∧ g.comp (whisker X) = p := by
  refine ⟨⟨Quot.lift (Sum.elim f p) ?_, continuous_quot_lift _ (f.continuous.sumElim p.continuous)⟩,
    ⟨rfl, rfl⟩, ?_⟩
  · rintro _ _ ⟨rfl, rfl⟩
    exact h
  · rintro g ⟨rfl, rfl⟩
    ext z
    induction z using Quot.ind with | mk a => ?_
    cases a <;> rfl

/-- A point of `X` and a point of the whisker are one point of the whiskered space only if they are
the base point and the end `0`. -/
theorem incl_eq_whisker_iff {x : X.right} {s : I} : incl X x = whisker X s ↔ x = X.pt ∧ s = 0 := by
  refine ⟨fun h => ?_, fun ⟨hx, hs⟩ => by rw [hx, hs, incl_pt]⟩
  -- the map to the product of `X` and the interval
  obtain ⟨g, ⟨h₁, h₂⟩, -⟩ := existsUnique_map (X := X)
    (⟨fun x => (x, 0), by fun_prop⟩ : C(X.right, X.right × I)) ⟨fun s => (X.pt, s), by fun_prop⟩ rfl
  have := congrArg g h
  rw [← ContinuousMap.comp_apply, ← ContinuousMap.comp_apply, h₁, h₂] at this
  exact ⟨congrArg Prod.fst this, (congrArg Prod.snd this).symm⟩

/-- The base point of the whiskered space is not that of `X`. -/
theorem incl_pt_ne_pt : incl X X.pt ≠ (whiskered X).pt := fun h =>
  one_ne_zero (incl_eq_whisker_iff.1 h).2

/-- The base point of the whiskered space does not lie in `X`. -/
theorem pt_notMem_range (X : PointedTopCat.{0}) :
    (whiskered X).pt ∉ Set.range (Whiskered.incl X.pt) := fun ⟨_, h⟩ =>
  one_ne_zero (incl_eq_whisker_iff.1 h).2

/-- A function on the cylinder of the whiskered space is continuous if it is continuous on the two
parts. -/
private theorem continuous_cylinder {Y : Type*} [TopologicalSpace Y]
    {F : (whiskered X).right × I → Y}
    (h₁ : Continuous fun p : X.right × I => F (incl X p.1, p.2))
    (h₂ : Continuous fun p : I × I => F (whisker X p.1, p.2)) : Continuous F := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_left (X₀ := X.right ⊕ I) ?_
  rw [← Homeomorph.sumProdDistrib.symm.comp_continuous_iff']
  exact continuous_sum_dom.2 ⟨h₁, h₂⟩

/-- The whiskered space is homotopy equivalent to `X`: the whisker is shaved off. -/
theorem nonempty_homotopyEquiv : Nonempty ((whiskered X).right ≃ₕ X.right) := by
  obtain ⟨r, ⟨h₁, h₂⟩, -⟩ := existsUnique_map (.id X.right) (.const I X.pt) rfl
  have h₁ (x) : r (incl X x) = x := DFunLike.congr_fun h₁ x
  have h₂ (s) : r (whisker X s) = X.pt := DFunLike.congr_fun h₂ s
  -- the whisker is shortened: at the time `t` the point `s` has moved to `t s`
  choose g hg using fun t : I => (existsUnique_map (X := X) (incl X)
    ((whisker X).comp ⟨fun s => t * s, by fun_prop⟩) (by simp [incl_pt])).exists
  have hg₁ (t x) : g t (incl X x) = incl X x := DFunLike.congr_fun (hg t).1 x
  have hg₂ (t s) : g t (whisker X s) = whisker X (t * s) := DFunLike.congr_fun (hg t).2 s
  have hc : Continuous fun p : (whiskered X).right × I => g p.2 p.1 :=
    continuous_cylinder (by simp only [hg₁]; exact (incl X).continuous.comp continuous_fst)
      (by simp only [hg₂]; exact (whisker X).continuous.comp (by fun_prop))
  refine ⟨⟨r, incl X, ⟨⟨⟨fun p => g p.1 p.2, hc.comp continuous_swap⟩, fun z => ?_, fun z => ?_⟩⟩,
    by rw [show r.comp (incl X) = .id _ from ContinuousMap.ext h₁]⟩⟩
  · rcases (range_union_range X).ge (Set.mem_univ z) with ⟨x, rfl⟩ | ⟨s, rfl⟩
    · simp [hg₁, h₁]
    · simp [hg₂, h₂, incl_pt]
  · rcases (range_union_range X).ge (Set.mem_univ z) with ⟨x, rfl⟩ | ⟨s, rfl⟩
    · simp [hg₁]
    · simp [hg₂]

/-- The base point of the whiskered space is non-degenerate. -/
theorem isWellPointed : IsWellPointed (whiskered X).pt := by
  intro Y _ φ H h
  -- the path along the whisker, followed by the given path `H`
  let γ : Path (φ (whisker X 0)) (φ (whisker X 1)) := ⟨φ.comp (whisker X), rfl, rfl⟩
  let δ : Path (φ (whisker X 1)) (H (⟨⟩, 1)) := ⟨H.comp ⟨fun t => (⟨⟩, t), by fun_prop⟩, h ⟨⟩, rfl⟩
  -- at the time `t` the whisker runs along the part `[0, (1 + t) / 2]` of this path
  let u (p : I × I) : I := ⟨p.1 * (1 + p.2) / 2, by
    have := p.1.2.1; have := p.2.2.1; positivity,
    by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2]⟩
  have hu : Continuous u := by fun_prop
  choose g hg using fun t : I => (existsUnique_map (X := X) (φ.comp (incl X))
    ((γ.trans δ : C(I, Y)).comp ⟨fun s => u (s, t), by fun_prop⟩) (by
      simp [u, incl_pt, Path.source])).exists
  have hg₁ (t x) : g t (incl X x) = φ (incl X x) := DFunLike.congr_fun (hg t).1 x
  have hg₂ (t s) : g t (whisker X s) = γ.trans δ (u (s, t)) := DFunLike.congr_fun (hg t).2 s
  have hc : Continuous fun p : (whiskered X).right × I => g p.2 p.1 :=
    continuous_cylinder
      (by simp only [hg₁]; exact (φ.comp (incl X)).continuous.comp continuous_fst)
      (by simp only [hg₂]; exact (γ.trans δ).continuous.comp hu)
  have h₀ (s : I) : γ.trans δ (u (s, 0)) = γ s := by
    rw [Path.trans_apply, dif_pos (by simp only [u, Set.Icc.coe_zero]; linarith [s.2.2])]
    exact congrArg γ (Subtype.ext (by simp only [u, Set.Icc.coe_zero]; ring))
  have h₁ (t : I) : γ.trans δ (u (1, t)) = δ t := by
    rw [Path.trans_apply]
    split_ifs with ht
    · simp only [u, Set.Icc.coe_one] at ht
      obtain rfl : t = 0 := Subtype.ext (le_antisymm (by change (t : ℝ) ≤ 0; linarith) t.2.1)
      exact (congrArg γ (Subtype.ext (by simp [u]) : _ = (1 : I))).trans δ.source.symm
    · exact congrArg δ (Subtype.ext (by simp only [u, Set.Icc.coe_one]; ring))
  refine ⟨⟨_, hc⟩, fun z => ?_, fun _ t => (hg₂ t 1).trans (h₁ t)⟩
  rcases (range_union_range X).ge (Set.mem_univ z) with ⟨x, rfl⟩ | ⟨s, rfl⟩
  · exact hg₁ 0 x
  · exact (hg₂ 0 s).trans (h₀ s)

end Published2.Whisker.Sanity
