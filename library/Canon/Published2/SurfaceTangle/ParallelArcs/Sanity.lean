/-
Tests for tangles of the bigon that consist of parallel arcs.
-/
import Canon.Lemmas.Skein.BigonBasis
import Canon.Lemmas.Skein.BigonCaps
import Canon.Lemmas.Skein.BigonCounitExists
import Canon.Lemmas.Skein.BigonHeightExchange
import Canon.Published2.SurfaceTangle.ParallelArcs

/-!
# Tests for parallel arcs

A tangle of the bigon consists of parallel arcs exactly when it is isotopic to a stack of single
arcs across the bigon; in particular the empty tangle does, and so do stacks of such tangles.  The
stated tangles of this kind represent the elements `α_{η, μ}` of the stated skein algebra of the
bigon.

The counit of that algebra takes only the values `0` and `1` on parallel arcs.  So an arc that
returns to the edge from which it comes does not consist of parallel arcs, and neither do two arcs
whose heights are in opposite orders on the two edges.
-/

namespace Published2.SurfaceTangle.ParallelArcsSanity

open scoped Manifold ContDiff

open Set Skein Skein.Bigon

variable {L : Type*} {n : ℕ}

/-- The tangles of the bigon. -/
abbrev BigonTangle (L : Type*) := SurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) L

/-- The isotopy class of a tangle of the bigon, in the monoid of these classes. -/
def cls (T : BigonTangle L) : StatedTangle.Class ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L :=
  Quot.mk _ T

/-- Tangles have the same class exactly when they are isotopic. -/
theorem cls_eq_cls {T T' : BigonTangle L} : cls T = cls T' ↔ IsIsotopic T T' :=
  Quot.eq

/-- The straight arcs are the parallel bands of the library. -/
theorem verticalFraming_straightArcs (n : ℕ) :
    verticalFraming (straightArcs n) (1 / 4) = Bigon.band (flat n) (flat n) := by
  funext j p
  simp [verticalFraming, straightArcs, Bigon.band, flat, verticalBand, path]

/-- The straight arcs form a tangle. -/
theorem isPresentation_straightArcs (n : ℕ)
    (c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    IsPresentation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) c (verticalFraming (straightArcs n) (1 / 4)) := by
  rw [verticalFraming_straightArcs]
  exact isTangleParam_band (fun _ _ h => one_le_abs_sub h) (fun _ _ h => one_le_abs_sub h) c

/-- The tangle of `n` parallel arcs with the labels `σ`. -/
noncomputable def standard (σ : Fin n → Bool → L) : BigonTangle L :=
  ofCurves (k := fun i : Fin 0 => i.elim0) (isPresentation_straightArcs n _) σ

/-- The points and the ends of the standard tangle. -/
theorem standard_val (σ : Fin n → Bool → L) : (standard σ).1 =
    (bandSystemSet (fun i : Fin 0 => i.elim0) (Bigon.band (flat n) (flat n)),
      bandEnds (Bigon.band (flat n) (flat n)) σ) := by
  rw [← verticalFraming_straightArcs]
  refine Prod.ext (congrArg (bandSystemSet · _) ?_) rfl
  exact funext fun i => i.elim0

/-- Parallel arcs, up to isotopy. -/
theorem isParallelArcs_iff {T : BigonTangle L} :
    IsParallelArcs T ↔ ∃ (n : ℕ) (σ : Fin n → Bool → L), cls T = cls (standard σ) :=
  exists_congr fun n => ⟨fun ⟨_, σ, e⟩ => ⟨σ, cls_eq_cls.2 e⟩, fun ⟨σ, e⟩ =>
    ⟨isPresentation_straightArcs n _, σ, cls_eq_cls.1 e⟩⟩

/-- For the two signs as labels, the standard tangles are those of `Skein.Bigon.arcs`. -/
theorem arcs_tangle_eq (η μ : Fin n → ℤˣ) :
    arcs.tangle 1 η μ = standard fun j b => bif b then μ j else η j := by
  have : (fun j : Fin n => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ)) = flat n :=
    funext fun j => by simp [flat]
  refine Subtype.ext ?_
  rw [standard_val]
  simp only [arcs.tangle, this]
  rfl

/-- The class of the tangle without arcs is the unit. -/
theorem cls_standard_zero (σ : Fin 0 → Bool → L) : cls (standard σ) = 1 := by
  refine congrArg cls (Subtype.ext (a2 := StatedTangle.empty _ _ _) ?_)
  rw [standard_val]
  refine Prod.ext ?_ (funext fun l => ?_)
  · simp [bandSystemSet, bandSet, arcBandSet, StatedTangle.empty]
  · simp [bandEnds, StatedTangle.empty]

/-- The class of `n + 1` parallel arcs is the class of the top arc times that of the other ones. -/
theorem cls_standard_succ (σ : Fin (n + 1) → Bool → L) :
    cls (standard σ) =
      cls (standard fun _ : Fin 1 => σ (.last n)) * cls (standard fun j => σ j.castSucc) :=
  (Quot.sound (isotopic_stack_flat σ _ _ _ _ (standard_val _) (standard_val _)
    (standard_val _))).symm

/-- **Products of single arcs.**  A tangle of the bigon consists of parallel arcs exactly when it is
isotopic to a stack of single arcs across the bigon. -/
theorem isParallelArcs_iff_mem_closure {T : BigonTangle L} :
    IsParallelArcs T ↔ cls T ∈
      Submonoid.closure (range fun s : Bool → L => cls (standard fun _ : Fin 1 => s)) := by
  rw [isParallelArcs_iff]
  constructor
  · rintro ⟨n, σ, e⟩
    rw [e]
    clear e
    induction n with
    | zero =>
      rw [cls_standard_zero]
      exact one_mem _
    | succ n ih =>
      rw [cls_standard_succ]
      exact mul_mem (Submonoid.subset_closure ⟨_, rfl⟩) (ih _)
  · intro h
    generalize cls T = x at h
    induction h using Submonoid.closure_induction_left with
    | one => exact ⟨0, fun i => i.elim0, (cls_standard_zero _).symm⟩
    | mul_left x hx y _ ih =>
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨n, σ, rfl⟩ := ih
      refine ⟨n + 1, Fin.snoc σ s, ?_⟩
      rw [cls_standard_succ]
      simp

/-- The empty tangle consists of parallel arcs. -/
theorem isParallelArcs_empty :
    IsParallelArcs (SurfaceTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) L) :=
  isParallelArcs_iff_mem_closure.2 (one_mem _)

/-- The stack of two tangles of parallel arcs consists of parallel arcs. -/
theorem isParallelArcs_stack {T T' : BigonTangle L} (h : IsParallelArcs T)
    (h' : IsParallelArcs T') : IsParallelArcs (T.stack T') :=
  isParallelArcs_iff_mem_closure.2
    (mul_mem (isParallelArcs_iff_mem_closure.1 h) (isParallelArcs_iff_mem_closure.1 h'))

/-- **The elements `α_{η, μ}`.**  A stated tangle of parallel arcs represents one of the elements
`α_{η, μ}` of the stated skein algebra of the bigon. -/
theorem exists_mk_eq_arcs (R : Type*) [CommRing R] (r : Rˣ) {T : BigonTangle ℤˣ}
    (h : IsParallelArcs T) :
    ∃ (n : ℕ) (η μ : Fin n → ℤˣ), StatedSkein.mk Bigon.orientation R r T = arcs R r η μ := by
  obtain ⟨n, σ, e⟩ := isParallelArcs_iff.1 h
  refine ⟨n, fun j => σ j false, fun j => σ j true, ?_⟩
  have hσ : (fun (j : Fin n) b => bif b then σ j true else σ j false) = σ := by
    funext j b
    cases b <;> rfl
  rw [arcs, arcs_tangle_eq, hσ]
  exact congrArg (fun x => Submodule.Quotient.mk (Finsupp.single x (1 : R))) e

/-- The tangles that define the elements `α_{η, μ}` consist of parallel arcs. -/
theorem isParallelArcs_arcs (η μ : Fin n → ℤˣ) : IsParallelArcs (arcs.tangle 1 η μ) :=
  isParallelArcs_iff.2 ⟨n, _, congrArg cls (arcs_tangle_eq η μ)⟩

/-- The counit of the stated skein algebra of the bigon is `0` or `1` on parallel arcs. -/
theorem counit_eq_zero_or_one {R : Type*} [CommRing R] {r : Rˣ}
    {ε : StatedSkein Bigon.orientation R r →ₗ[R] R}
    (hε : ∀ (n : ℕ) (η μ : Fin n → ℤˣ), ε (arcs R r η μ) = if η = μ then 1 else 0)
    {T : BigonTangle ℤˣ} (h : IsParallelArcs T) :
    ε (StatedSkein.mk _ R r T) = 0 ∨ ε (StatedSkein.mk _ R r T) = 1 := by
  obtain ⟨n, η, μ, e⟩ := exists_mk_eq_arcs R r h
  rw [e, hε]
  split_ifs
  · exact .inr rfl
  · exact .inl rfl

/-- Two arcs across the bigon whose heights are in opposite orders on the two edges are not
parallel. -/
theorem not_isParallelArcs_twist :
    ¬ IsParallelArcs (levelTangle ![0, 1] ![1, 0] ![0, 1] injective_levels₂ separated_twist₂
      separated_flat₂ (endLabels (![1, 1] : Fin 2 → ℤˣ) ![1, 1])) := by
  intro h
  set r : ℚˣ := Units.mk0 2 two_ne_zero
  obtain ⟨ε, hε⟩ := exists_counit ℚ r
  obtain ⟨Y, hY, hY0, -⟩ := exists_heightExchange ℚ r
  have h1 := congrArg ε (hY 1 1 1 1)
  have h2 : levelTangle ![0, 1] ![0, 1] ![0, 1] injective_levels₂ separated_flat₂ separated_flat₂
      (endLabels ![1, 1] ![1, 1]) = arcs.tangle 1 (![1, 1] : Fin 2 → ℤˣ) ![1, 1] := by
    have e : flat 2 = ![0, 1] := by
      ext j
      fin_cases j <;> simp [flat]
    simp only [arcs_one_eq_levelTangle, e]
  rw [hY0, smul_zero, zero_add, h2, map_smul] at h1
  have h3 := hε 2 ![1, 1] ![1, 1]
  rw [arcs, h1, if_pos rfl] at h3
  rcases counit_eq_zero_or_one hε h with h4 | h4
  · rw [h4] at h3
    simp at h3
  · rw [h4] at h3
    norm_num [r] at h3

/-- An arc that returns to the edge from which it comes is not parallel. -/
theorem not_isParallelArcs_rightCapTangle :
    ¬ IsParallelArcs (rightCapTangle fun b => bif b then (1 : ℤˣ) else -1) := by
  intro h
  set r : ℚˣ := Units.mk0 2 two_ne_zero
  obtain ⟨ε, hε⟩ := exists_counit ℚ r
  have h1 : StatedSkein.mk Bigon.orientation ℚ r (rightCapTangle fun b => bif b then 1 else -1) =
      ((r⁻¹ : ℚˣ) : ℚ) • StatedSkein.mk Bigon.orientation ℚ r (StatedTangle.empty _ _ _) :=
    sub_eq_zero.1 ((Submodule.Quotient.mk_eq_zero _).2 (trivialArc_mem_statedSkeinSubmodule
      (isTrivialArcUnion_rightCapTangle fun b => bif b then 1 else -1)))
  have h2 := hε 0 (fun i => i.elim0) fun i => i.elim0
  rw [arcs, arcs_zero, if_pos rfl] at h2
  have h3 := congrArg ε h1
  rw [map_smul, h2] at h3
  rcases counit_eq_zero_or_one hε h with h4 | h4
  · rw [h4] at h3
    simp [r] at h3
  · rw [h4] at h3
    norm_num [r] at h3

end Published2.SurfaceTangle.ParallelArcsSanity
