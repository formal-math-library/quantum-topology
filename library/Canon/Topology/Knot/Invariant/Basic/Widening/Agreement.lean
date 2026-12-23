import Canon.Topology.Knot.Invariant.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace LinkType

open Set
open scoped ContDiff

variable {n : ℕ}

/-- A helper lemma: a smooth family of links over a parameter set `I` containing `a` and `b`,
run through `u ↦ a + (b - a) σ(u - c)` with `σ` a smooth transition function (`0` for `u ≤ c`,
`1` for `u ≥ c + 1`), gives for each component a map smooth on all of `ℝ × ℝ`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.1 (unnumbered).
-/
theorem contDiff_reparam_family {I : Set ℝ} {F : ℝ → ParametrizedLink n}
    (hF : ∀ i, IsSmoothCircleFamily I fun u z => (F u).toFun (i, z)) {a b : ℝ} (ha : a ∈ I)
    (hb : b ∈ I) (c : ℝ) (i : Fin n) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (F (a + (b - a) * Real.smoothTransition (p.1 - c))).toFun (i, Circle.exp p.2) := by
  rw [← contDiffOn_univ]
  have hmap : MapsTo (fun p : ℝ × ℝ => (a + (b - a) * Real.smoothTransition (p.1 - c), p.2))
      univ (I ×ˢ univ) := by
    intro p _
    refine ⟨(hF i).1.uIcc_subset ha hb ?_, mem_univ _⟩
    have h0 := Real.smoothTransition.nonneg (p.1 - c)
    have h1 := Real.smoothTransition.le_one (p.1 - c)
    rw [mem_uIcc]
    rcases le_total a b with hab | hab
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (a + (b - a) * Real.smoothTransition (p.1 - c), p.2) :=
    (contDiff_const.add (contDiff_const.mul
      ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_fst.sub contDiff_const)))).prodMk
      contDiff_snd
  exact (hF i).2.comp hs.contDiffOn hmap

/-- Isotopy of links is transitive: the two isotopies, each run through a smooth transition
function so that it is constant near its ends, are glued into one smooth family over `ℝ`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.1 (unnumbered).
-/
theorem isotopic_trans {L L' L'' : ParametrizedLink n} (h₁ : L.Isotopic L')
    (h₂ : L'.Isotopic L'') : L.Isotopic L'' := by
  obtain ⟨I, F, hF, a, ha, b, hb, rfl, rfl⟩ := h₁
  obtain ⟨J, G, hG, c, hc, d, hd, hGc, rfl⟩ := h₂
  set F' : ℝ → ParametrizedLink n := fun u => F (a + (b - a) * Real.smoothTransition (u - 0))
  set G' : ℝ → ParametrizedLink n := fun u => G (c + (d - c) * Real.smoothTransition (u - 2))
  have hF1 : ∀ u, 1 ≤ u → F' u = F b := fun u hu => by
    simp only [F', Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ u - 0)]
    ring_nf
  have hG2 : ∀ u, u ≤ 2 → G' u = F b := fun u hu => by
    simp only [G', Real.smoothTransition.zero_of_nonpos (by linarith : u - 2 ≤ 0)]
    rw [← hGc]
    ring_nf
  refine ⟨univ, fun u => if u ≤ 3 / 2 then F' u else G' u, fun i => ⟨ordConnected_univ, ?_⟩,
    0, mem_univ _, 3, mem_univ _, ?_, ?_⟩
  · rw [univ_prod_univ, contDiffOn_univ, contDiff_iff_contDiffAt]
    intro p
    by_cases h : p.1 < 3 / 2
    · refine (contDiff_reparam_family hF ha hb 0 i).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with q hq
      simp only [if_pos hq.le, F']
    · refine (contDiff_reparam_family hG hc hd 2 i).contDiffAt.congr_of_eventuallyEq ?_
      have h1 : (1 : ℝ) < p.1 := by linarith [not_lt.1 h]
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h1] with q hq
      split_ifs with hq'
      · rw [hF1 _ hq.le, ← hG2 q.1 (by linarith)]
      · rfl
  · show (if (0 : ℝ) ≤ 3 / 2 then F' 0 else G' 0) = F a
    rw [if_pos (by norm_num)]
    simp [F', Real.smoothTransition.zero]
  · have : ¬ (3 : ℝ) ≤ 3 / 2 := by norm_num
    simp only [this, if_false, G']
    rw [Real.smoothTransition.one_of_one_le (by norm_num)]
    ring_nf

/-- Isotopy of links with `n` components, the relation whose classes are the link types, is an
equivalence relation (reflexive by the constant family, symmetric by exchanging the two end
parameters, transitive by `LinkType.isotopic_trans`).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.1 (unnumbered).
-/
theorem isotopic_equivalence : Equivalence (ParametrizedLink.Isotopic (n := n)) where
  refl L := ⟨univ, fun _ => L, fun i => ⟨ordConnected_univ,
    ((L.contDiff' i).comp contDiff_snd).contDiffOn⟩, 0, mem_univ _, 0, mem_univ _, rfl, rfl⟩
  symm := by
    rintro L L' ⟨I, F, hF, a, ha, b, hb, hFa, hFb⟩
    exact ⟨I, F, hF, b, hb, a, ha, hFb, hFa⟩
  trans := isotopic_trans

/-- Two parametrized links have the same link type exactly when they are isotopic: the quotient
`LinkType n` has as its points the equivalence classes of isotopy, with no further
identifications.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.1 (unnumbered).
-/
theorem mk_eq_mk_iff_isotopic (L L' : ParametrizedLink n) :
    LinkType.mk L = LinkType.mk L' ↔ L.Isotopic L' :=
  ⟨fun h => isotopic_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

/-- Every link type is the link type `LinkType.mk L` of a parametrized link `L`: each point of
`LinkType n` is a class.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.1 (unnumbered).
-/
theorem exists_mk_eq (K : LinkType n) : ∃ L, LinkType.mk L = K :=
  Quot.exists_rep K

end LinkType
