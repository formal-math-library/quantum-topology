import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Graph

/-!
# Tests for the generators and graphs of the Soergel calculus

The degrees and boundaries of the generators, the boundary words of the `2m`-valent vertices for
`m = 2, 3`, and graphs that do and do not compose.
-/

noncomputable section

open Module
open CoxeterSystem (braidWord alternatingWord)

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)

theorem dot_degree (s : B) :
    (Generator.startDot s : P.Generator).degree = 1 ∧
      (Generator.endDot s : P.Generator).degree = 1 :=
  ⟨rfl, rfl⟩

theorem trivalent_degree (s : B) :
    (Generator.merge s : P.Generator).degree = -1 ∧
      (Generator.split s : P.Generator).degree = -1 :=
  ⟨rfl, rfl⟩

theorem vertex_degree (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) :
    (Generator.vertex s t hst hm : P.Generator).degree = 0 :=
  rfl

theorem box_degree (i : ℤ) (f : SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    (Generator.box i f : P.Generator).degree = i :=
  rfl

theorem trivalent_boundary (s : B) :
    (Generator.merge s : P.Generator).bottom = [s, s] ∧
      (Generator.merge s : P.Generator).top = [s] ∧
      (Generator.split s : P.Generator).bottom = [s] ∧
      (Generator.split s : P.Generator).top = [s, s] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem vertex_boundary_two (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) (h2 : M s t = 2) :
    (Generator.vertex s t hst hm : P.Generator).bottom = [s, t] ∧
      (Generator.vertex s t hst hm : P.Generator).top = [t, s] := by
  simp [Generator.bottom, Generator.top, braidWord, h2, M.symmetric t s, alternatingWord]

theorem vertex_boundary_three (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) (h3 : M s t = 3) :
    (Generator.vertex s t hst hm : P.Generator).bottom = [t, s, t] ∧
      (Generator.vertex s t hst hm : P.Generator).top = [s, t, s] := by
  simp [Generator.bottom, Generator.top, braidWord, h3, M.symmetric t s, alternatingWord]

theorem barbell_isGraph (s : B) :
    IsGraph [(⟨[], .startDot s, []⟩ : P.Layer), ⟨[], .endDot s, []⟩] [] [] 2 := by
  simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
    Generator.top, Generator.degree]

theorem endDot_not_isGraph (s : B) (y : List B) (n : ℤ) :
    ¬ IsGraph [(⟨[], .endDot s, []⟩ : P.Layer)] [] y n := by
  simp [isGraph_cons_iff, Layer.bottom, Generator.bottom]

theorem isGraph_unique {ls : List P.Layer} {x y x' y' : List B} {n n' : ℤ} (hne : ls ≠ [])
    (h : IsGraph ls x y n) (h' : IsGraph ls x' y' n') : x = x' ∧ y = y' ∧ n = n' := by
  induction ls generalizing x x' n n' with
  | nil => exact absurd rfl hne
  | cons a ls ih =>
    rw [isGraph_cons_iff] at h h'
    rcases ls with _ | ⟨b, ls⟩
    · rw [isGraph_nil_iff] at h h'
      exact ⟨h.1.trans h'.1.symm, h.2.1.symm.trans h'.2.1, by linarith [h.2.2, h'.2.2]⟩
    · obtain ⟨-, hy, hn⟩ := ih (List.cons_ne_nil b ls) h.2 h'.2
      exact ⟨h.1.trans h'.1.symm, hy, by linarith⟩

theorem cup_isGraph (s : B) :
    IsGraph [(⟨[], .startDot s, []⟩ : P.Layer), ⟨[], .split s, []⟩] [] [s, s] 0 := by
  simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
    Generator.top, Generator.degree]

theorem linearForm_box (v : Dual k h) :
    ∃ i f, (Generator.box i f : P.Generator).degree = 2 ∧
      (f : SymmetricAlgebra k (Dual k h)) = SymmetricAlgebra.ι k _ v :=
  ⟨2, ⟨_, Submodule.mem_iSup_of_mem 1 <| Submodule.mem_iSup_of_mem (by norm_num)
    (by rw [pow_one]; exact LinearMap.mem_range_self _ v)⟩, rfl, rfl⟩

theorem eq_box_of_no_strands (g : P.Generator) (hbot : g.bottom = []) (htop : g.top = []) :
    ∃ i f, g = .box i f := by
  rcases g with s | s | s | s | ⟨s, t, hst, hm⟩ | ⟨i, f⟩
  case box => exact ⟨i, f, rfl⟩
  case vertex =>
    have hlen := congrArg List.length hbot
    simp [Generator.bottom, braidWord] at hlen
    exact absurd hlen hm
  all_goals simp [Generator.bottom, Generator.top] at hbot htop

theorem side_strands_isGraph (l r : List B) (s : B) :
    IsGraph [(⟨l, .endDot s, r⟩ : P.Layer), ⟨l, .startDot s, r⟩] (l ++ (s :: r)) (l ++ (s :: r))
      2 := by
  simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
    Generator.top, Generator.degree]

theorem stack_degree {ls ls' : List P.Layer} {x y z : List B} {m n : ℤ} (h₁ : IsGraph ls x y m)
    (h₂ : IsGraph ls' y z n) : IsGraph (ls ++ ls') x z (m + n) :=
  h₁.append h₂

end CoxeterMatrix.Realization

end
