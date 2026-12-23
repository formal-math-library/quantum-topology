import Canon.Lemmas.Tangle.PassSingular
import Canon.Published2.Subtangle
import Canon.Published3.Tangle.Subtangle
import Canon.Tangle.SingularStringLink.Sanity

/-!
# Tests for some strings of a singular string link

All strings give the singular string link back. A complete resolution of all strings gives one of
the chosen strings, which consists of the subtangles with these strings. A singular string link
without a double point on the chosen strings becomes a string link.
-/

namespace Published3

open Set TangleB
open scoped ContDiff

variable {n m k l : ℕ} {p : Fin n → ℝ} (K : SingularStringLink p k)

/-- Property. All strings together form the whole singular string link. -/
theorem singularSublink_refl (h : ∀ j, j ∈ range (Function.Embedding.refl (Fin k)) ↔
    ∀ b, (K.branch j b).1 ∈ range (Function.Embedding.refl (Fin n))) :
    (singularSublink K (.refl _) (.refl _) h).height = K.height ∧
      (singularSublink K (.refl _) (.refl _) h).strand = K.strand ∧
      (singularSublink K (.refl _) (.refl _) h).branch = K.branch :=
  ⟨rfl, rfl, funext fun _ => funext fun _ =>
    Prod.ext ((Function.Embedding.refl (Fin n)).left_inv_of_invOfMemRange _) rfl⟩

/-- Property. Each double point of the new singular string link is one of the old one: the points
`g 0, g 1, …` of space at which two of the chosen strings, or one of them and itself, meet. -/
theorem singularSublink_doublePoint (f : Fin m ↪ Fin n) (g : Fin l ↪ Fin k)
    (h : ∀ j, j ∈ range g ↔ ∀ b, (K.branch j b).1 ∈ range f) (j : Fin l) (b : Bool) :
    (singularSublink K f g h).strand ((singularSublink K f g h).branch j b).1
        ((singularSublink K f g h).branch j b).2 =
      K.strand (K.branch (g j) b).1 (K.branch (g j) b).2 := by
  simp only [singularSublink, f.left_inv_of_invOfMemRange]

/-- Property. If all double points lie on the chosen strings, then the chosen strings of the tangles
in a complete resolution form a complete resolution of the new singular string link. -/
theorem isResolution_singularSublink {T : (Fin k → Bool) → TangleB n 0} (hT : K.IsResolution T)
    (f : Fin m ↪ Fin n) (h : ∀ j, j ∈ range (Function.Embedding.refl (Fin k)) ↔
      ∀ b, (K.branch j b).1 ∈ range f) :
    (singularSublink K f (.refl _) h).IsResolution fun ε => Published2.subtangle (T ε) f (.refl _) := by
  obtain ⟨F, ⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := hT
  have hb (r : Fin m × ℝ) (j : Fin k) (b : Bool) :
      r = (singularSublink K f (.refl _) h).branch j b ↔ (f r.1, r.2) = K.branch j b := by
    rw [Prod.ext_iff, Prod.ext_iff, ← f.apply_eq_iff_eq]
    simp only [singularSublink, f.left_inv_of_invOfMemRange]
    rfl
  refine ⟨fun u i => F u (f i), ⟨fun i => h1 (f i), fun i => h2 (f i), fun u i => h3 u (f i),
    fun u i => h4 u (f i), fun u i => h5 u (f i), fun u q q' hq hq' => ?_, fun u j hj => ?_⟩,
    fun ε => ⟨⟨(h8 ε).1.1, fun i => (h8 ε).1.2 (f i)⟩, (h8 ε).2.1, fun i => (h8 ε).2.2 (f i)⟩⟩
  · simp only [hb]
    rw [h6 u (f q.1, q.2) (f q'.1, q'.2) hq hq']
    exact or_congr_left (by rw [Prod.ext_iff, Prod.ext_iff, f.apply_eq_iff_eq])
  · simp only [singularSublink, f.left_inv_of_invOfMemRange]
    exact h7 u j hj

/-- Property. If no double point has both branches on the chosen strings, then these strings form a
string link. -/
theorem exists_isStringLink_singularSublink (f : Fin m ↪ Fin n) (g : Fin 0 ↪ Fin k)
    (h : ∀ j, j ∈ range g ↔ ∀ b, (K.branch j b).1 ∈ range f) :
    ∃ T : TangleB m 0, T.IsStringLink (p ∘ f) ∧ ∀ i, T.arc i = K.strand (f i) := by
  obtain ⟨T, hT, -, hs⟩ := (singularSublink K f g h).exists_isStringLink
  exact ⟨T, hT, hs⟩

/-! ### Examples -/

/-- Example. Two strings that meet in a double point keep it, with its branches in their order: the
first branch is at the middle of the second string. -/
theorem singularSublink_pass :
    ∃ h, (singularSublink (passSingular 1 one_pos) (.refl _) (.refl _) h).branch 0 true =
      (1, 1 / 2) :=
  ⟨fun j => by simp, Prod.ext ((Function.Embedding.refl (Fin 2)).left_inv_of_invOfMemRange
    ⟨((passSingular 1 one_pos).branch 0 true).1, by simp⟩) rfl⟩

/-- Example. Each of these two strings alone has no double point. -/
theorem singularSublink_pass_single (i : Fin 2) :
    ∃ h, (singularSublink (passSingular 1 one_pos)
        ⟨fun _ : Fin 1 => i, fun _ _ _ => Subsingleton.elim _ _⟩
        ⟨Fin.elim0, fun j => j.elim0⟩ h).strand 0 =
      (passSingular 1 one_pos).strand i := by
  refine ⟨fun j => ⟨fun ⟨j', _⟩ => j'.elim0, fun h => ?_⟩, rfl⟩
  obtain ⟨_, h1⟩ := h true
  obtain ⟨_, h2⟩ := h false
  have h3 : (1 : Fin 2) = 0 := h1.symm.trans h2
  exact absurd h3 (by decide)

end Published3
