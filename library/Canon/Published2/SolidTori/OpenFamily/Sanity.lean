/-
Tests for families of disjoint open solid tori.
-/
import Canon.Published2.SolidTori.OpenFamily
import Canon.Published2.SolidTori.Meridian
import Canon.Lemmas.Knot.OpenCore
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubeTopology

/-!
# Tests for disjoint open solid tori

A tube of a smooth link is a family of disjoint open solid tori with the components as cores, so
that every link of three-space is the link of such a family.  The closed unit discs of a family give
a family of disjoint solid tori in the sense of `Published2.SolidTori.IsDisjointFamily`.  Open solid
tori that overlap although their cores are disjoint, a solid torus in a space of one more dimension
and a double covering of a solid torus are excluded.
-/

namespace Published2.SolidTori.OpenFamilySanity

open Metric Topology
open scoped Manifold ContDiff

/-- The closed unit discs of disjoint open solid tori form a disjoint family of solid tori. -/
theorem isDisjointFamily_restrict {X ι : Type*} [TopologicalSpace X] {T : ι → Circle × ℂ → X}
    (h : IsOpenFamily T) :
    IsDisjointFamily fun i (p : Circle × closedBall (0 : ℂ) 1) => T i (p.1, p.2) where
  isEmbedding i := (h.isOpenEmbedding i).isEmbedding.comp
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  disjoint i j hij := (h.disjoint hij).mono
    (Set.range_comp_subset_range (Prod.map id Subtype.val) (T i))
    (Set.range_comp_subset_range (Prod.map id Subtype.val) (T j))

/-- A tube of a smooth link, read as a family of maps of `S¹ × ℂ`, is a family of disjoint open
solid tori, and its cores are the components of the link. -/
theorem isOpenFamily_tube {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) :
    IsOpenFamily (fun i (p : Circle × ℂ) => T i (Complex.arg p.1, p.2)) ∧
      ∀ i t, T i (Complex.arg (Circle.exp t), 0) = L i t := by
  have key : ∀ i (p : ℝ × ℂ), T i (Complex.arg (Circle.exp p.1), p.2) = T i p := fun i p =>
    T.apply_arg_exp i p.1 p.2
  refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, fun i t => (key i (t, 0)).trans (T.core i t)⟩
  · refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · simpa using T.continuous_apply_int_mul_arg i 1
    · rintro ⟨z, w⟩ ⟨z', w'⟩ h
      obtain ⟨-, hw, k, hk⟩ := T.injective h
      refine Prod.ext ?_ hw
      rw [← Circle.exp_arg z, ← Circle.exp_arg z']
      exact Circle.exp_eq_exp.2 ⟨k, by linear_combination hk⟩
    · intro U hU
      have h : (fun p : Circle × ℂ => T i (Complex.arg p.1, p.2)) '' U =
          T i '' ((fun p : ℝ × ℂ => (Circle.exp p.1, p.2)) ⁻¹' U) := by
        ext x
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(Complex.arg p.1, p.2), by simpa [Circle.exp_arg] using hp, rfl⟩
        · rintro ⟨p, hp, rfl⟩
          exact ⟨_, hp, key i p⟩
      rw [h]
      exact T.isOpenMap i _ (hU.preimage (by fun_prop))
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij (T.injective hq).1.symm

/-- Every link of three-space is the link of a family of disjoint open solid tori. -/
theorem exists_isOpenFamily {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ T : Fin n → Circle × ℂ → EuclideanSpace ℝ (Fin 3), IsOpenFamily T ∧
      ∀ i t, T i (Circle.exp t, 0) = L i t := by
  obtain ⟨T⟩ := Knot.Tube.nonempty L
  exact ⟨_, isOpenFamily_tube T⟩

/-- A knot with a closed tube in the library's sense is the core of an open solid torus. -/
theorem exists_isOpenFamily_of_isTube {M : Type*} [TopologicalSpace M] {K : Set M}
    {ν : Circle × closedBall (0 : ℂ) 1 → M} (h : Knot.IsTube K ν) :
    ∃ T : Unit → Circle × ℂ → M, IsOpenFamily T ∧ Set.range (fun z => T () (z, 0)) = K := by
  obtain ⟨f, hf, hK⟩ := h.exists_isOpenEmbedding_core
  exact ⟨fun _ => f, ⟨fun _ => hf, fun i j hij => (hij rfl).elim⟩, hK⟩

/-- Two open solid tori that overlap do not form a family, although their cores are disjoint. -/
theorem not_isOpenFamily_overlap :
    ¬ IsOpenFamily (fun (b : Bool) (p : Circle × ℂ) => (p.1, p.2 + if b then 1 else 0)) ∧
      ∀ z z' : Circle, ((z, 0 + if true then 1 else 0) : Circle × ℂ) ≠
        (z', 0 + if false then 1 else 0) := by
  refine ⟨fun h => ?_, fun z z' h => ?_⟩
  · refine Set.disjoint_left.1 (h.disjoint Bool.false_ne_true) ⟨(1, 1), rfl⟩ ⟨(1, 0), ?_⟩
    simp
  · simpa using congrArg Prod.snd h

/-- An open solid torus embedded in a space of one more dimension is not open there. -/
theorem not_isOpenFamily_thin :
    ¬ IsOpenFamily (fun (_ : Unit) (p : Circle × ℂ) => (p, (0 : ℝ))) := fun h => by
  have h1 := (h.isOpenEmbedding ()).isOpen_range
  have h2 : Set.range (fun p : Circle × ℂ => (p, (0 : ℝ))) = Set.univ ×ˢ {0} := by
    ext ⟨p, s⟩
    simp [eq_comm]
  rw [h2] at h1
  have h3 : IsOpen ({0} : Set ℝ) := by
    have := h1.preimage (f := fun s : ℝ => (((1 : Circle), (0 : ℂ)), s)) (by fun_prop)
    simpa using this
  exact not_isOpen_singleton (0 : ℝ) h3

/-- The double covering of a solid torus by another one is not a parametrisation. -/
theorem not_isOpenFamily_double :
    ¬ IsOpenFamily (fun (_ : Unit) (p : Circle × ℂ) => (p.1 ^ 2, p.2)) := fun h => by
  have h1 := (h.isOpenEmbedding ()).injective (a₁ := (1, 0)) (a₂ := (-1, 0)) (by simp)
  have h2 : (1 : ℂ) = -1 := congrArg (fun p : Circle × ℂ => (p.1 : ℂ)) h1
  norm_num at h2

end Published2.SolidTori.OpenFamilySanity
