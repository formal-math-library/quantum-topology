/-
Tests for the grading of the space of open Jacobi diagrams.
-/
import Canon.Lemmas.Jacobi.DegreeOnePart
import Canon.Lemmas.Jacobi.Forest.LegPart
import Canon.Published3.Jacobi.OpenGrading

/-!
# Tests for the grading of the space of open Jacobi diagrams

* The space is the direct sum of the parts `Published3.openPart`, and the parts of one degree add up
  to the part of this degree.
* The strut has degree one and two legs, the tripod degree two and three legs.  Two struts with legs
  of three colours have degree two and four legs: the legs of all colours are counted.
* A diagram of degree `n` has at most `2 n` legs.  A diagram without legs is empty.
-/

namespace Published3.OpenGradingSanity

open Jacobi SmallDiagram TangleDiagram TangleSpace

variable (k : Type*) [CommRing k] (S : Type)

variable {S} in
/-- A diagram lies in the part of its degree and its number of legs. -/
theorem of_mem (D : TangleDiagram S) :
    of k _ D ∈ openPart k S D.degree (Fintype.card D.L) := by
  refine Submodule.subset_span ⟨D, rfl, ?_, rfl⟩
  obtain ⟨r, hr⟩ := D.even_card_halfEdge
  unfold degree
  omega

/-- The number of all vertices is not changed by the relations between diagrams with free legs. -/
theorem isFreeCount_card :
    IsFreeCount fun D : TangleDiagram S => Fintype.card D.V + Fintype.card D.L where
  iso D E h := congrArg₂ _ (isFreeCount_card_V.iso D E h) (isFreeCount_card_L.iso D E h)
  swapSlots _ _ _ _ := rfl
  ihxSwap _ _ _ _ _ _ := rfl

/-- There is a linear map that is the identity on one part and vanishes on all others. -/
theorem exists_proj (n q : ℕ) :
    ∃ p : Module.End k (TangleSpace k fun _ : S => SiteKind.asterisk),
      ∀ m r, ∀ x ∈ openPart k S m r, p x = if (m, r) = (n, q) then x else 0 := by
  refine ⟨legPart k q ∘ₗ countPart k (isFreeCount_card S) (2 * n), fun m r x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, h1, h2, rfl⟩ := hx
    rw [LinearMap.comp_apply, countPart_of, h2]
    by_cases h : m = n
    · subst h
      rw [if_pos rfl, countPart_of, h1]
      simp
    · rw [if_neg (by omega), map_zero, if_neg fun h' => h (congrArg Prod.fst h')]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]; split_ifs <;> simp
  | smul r x _ hx => rw [map_smul, hx]; split_ifs <;> simp

/-- **The grading**: the space of open diagrams is the direct sum of its parts. -/
theorem isInternal_openPart :
    DirectSum.IsInternal fun p : ℕ × ℕ => openPart k S p.1 p.2 := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro i
    obtain ⟨p, hp⟩ := exists_proj k S i.1 i.2
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have h : (⨆ q, ⨆ (_ : q ≠ i), openPart k S q.1 q.2) ≤ LinearMap.ker p :=
      iSup_le fun q => iSup_le fun hq y hy => by
        rw [LinearMap.mem_ker, hp _ _ y hy, if_neg hq]
    rw [← LinearMap.mem_ker.1 (h hx'), hp _ _ x hx, if_pos rfl]
  · refine eq_top_iff.2 fun x hx => ?_
    clear hx
    induction x using induction_on with
    | h0 => exact Submodule.zero_mem _
    | hof D => exact Submodule.mem_iSup_of_mem (D.degree, Fintype.card D.L) (of_mem k D)
    | hadd x y hx hy => exact Submodule.add_mem _ hx hy
    | hsmul r x hx => exact Submodule.smul_mem _ r hx

/-- The parts of degree `n` add up to the part of degree `n` of the space of diagrams. -/
theorem iSup_openPart (n : ℕ) :
    ⨆ q, openPart k S n q = degreePart k (fun _ : S => SiteKind.asterisk) n := by
  refine le_antisymm (iSup_le fun q => Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨D, -, h, rfl⟩
    exact ⟨D, by unfold degree; omega, rfl⟩
  · rintro _ ⟨D, rfl, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (of_mem k D)

/-- A diagram of degree `n` has at most `2 n` legs. -/
theorem openPart_eq_bot {n q : ℕ} (h : 2 * n < q) : openPart k S n q = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨D, h1, h2, -⟩
  omega

/-- A diagram without legs is empty, so in positive degree the part without legs vanishes. -/
theorem openPart_zero_eq_bot {n : ℕ} (h : n ≠ 0) : openPart k S n 0 = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨D, h1, h2, -⟩
  have := D.card_V_eq_zero_of_card_L_eq_zero h1
  omega

variable {k S} in
/-- A diagram that is not zero lies in no other part. -/
theorem of_mem_iff {D : TangleDiagram S} (hD : of k (fun _ : S => SiteKind.asterisk) D ≠ 0)
    {n q : ℕ} : of k _ D ∈ openPart k S n q ↔ n = D.degree ∧ q = Fintype.card D.L := by
  refine ⟨fun h => ?_, fun h => h.1 ▸ h.2 ▸ of_mem k D⟩
  obtain ⟨p, hp⟩ := exists_proj k S n q
  have h1 := hp _ _ _ (of_mem k D)
  rw [hp _ _ _ h, if_pos rfl] at h1
  by_contra h2
  exact hD (h1.trans (if_neg fun h3 => h2 ⟨(congrArg Prod.fst h3).symm,
    (congrArg Prod.snd h3).symm⟩))

/-- The strut has degree one and two legs. -/
theorem strut_mem_iff {n q : ℕ} :
    of ℤ _ strut ∈ openPart ℤ Unit n q ↔ n = 1 ∧ q = 2 :=
  of_mem_iff fun h => by
    have h1 := congrArg (legCount ℤ _ fun _ => 1) h
    rw [legCount_of, map_zero] at h1
    exact one_ne_zero h1

/-- The tripod has degree two and three legs. -/
theorem tripod_mem : of ℤ _ tripod ∈ openPart ℤ Unit 2 3 :=
  of_mem ℤ tripod

/-- Two struts with legs of three colours have degree two and four legs. -/
theorem twoStruts_mem_iff {n q : ℕ} :
    of ℤ _ twoStruts ∈ openPart ℤ (Fin 3) n q ↔ n = 2 ∧ q = 4 :=
  of_mem_iff fun h => by
    have h1 := congrArg (legCount ℤ _ fun _ => 1) h
    rw [legCount_of, map_zero] at h1
    exact one_ne_zero h1

end Published3.OpenGradingSanity
