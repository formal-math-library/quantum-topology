/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Braid.ClosedBraid.OfConfLoop
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.ConfLoop.HolonomyPerm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Braids of loops of points of the complex plane

A loop of finitely many distinct points of `ℂ` is drawn in the half-plane of radius and height by
`y ↦ (exp (im y), re y)`.  Its braid is the braid of a word which a homotopic loop reads; it is
determined up to conjugacy.  A counterclockwise turn of the points is a positive twist.

## Main definitions

* `SkeinStructure.PlaneCurve.IsPlaneLoop`, `SkeinStructure.PlaneCurve.PlaneHomotopic`.
* `SkeinStructure.PlaneCurve.HasPlaneBraid π Y β`: the loop `Y` has the braid `β`.

## Main results

* `SkeinStructure.PlaneCurve.IsPlaneLoop.exists_hasPlaneBraid`: there is a braid.
* `SkeinStructure.PlaneCurve.HasPlaneBraid.isConj`: it is unique up to conjugacy.
* `SkeinStructure.PlaneCurve.HasPlaneBraid.of_homotopic`: it is invariant under homotopy.
* `SkeinStructure.PlaneCurve.HasPlaneBraid.isClosure`: a link swept by the loop is its closure.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.PlaneCurve

open Braid

variable {n m : ℕ} {A : Type*}

/-- A smooth loop of pairwise distinct points of the plane, with monodromy `π`. -/
structure IsPlaneLoop (π : Equiv.Perm A) (Y : A → ℝ → ℂ) : Prop where
  contDiff : ∀ a, ContDiff ℝ ∞ (Y a)
  injective : ∀ θ a b, Y a θ = Y b θ → a = b
  shift : ∀ a θ, Y a (θ + 2 * Real.pi) = Y (π a) θ

/-- A smooth homotopy through loops of points with the monodromy `π`. -/
def PlaneHomotopic (π : Equiv.Perm A) (Y Y' : A → ℝ → ℂ) : Prop :=
  ∃ H : ℝ → A → ℝ → ℂ, (∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => H p.1 a p.2) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, IsPlaneLoop π (H u)) ∧ H 0 = Y ∧ H 1 = Y'

/-- The radius at which a point of the plane is drawn. -/
def pageRadius (Y : A → ℝ → ℂ) (a : A) (θ : ℝ) : ℝ := Real.exp (Y a θ).im

/-- The height at which a point of the plane is drawn. -/
def pageHeight (Y : A → ℝ → ℂ) (a : A) (θ : ℝ) : ℝ := (Y a θ).re

variable {π : Equiv.Perm A} {Y Y' Y'' : A → ℝ → ℂ}

/-- A loop in the plane is a loop of configurations on the page. -/
theorem IsPlaneLoop.isConfLoop (h : IsPlaneLoop π Y) :
    IsConfLoop π (pageRadius Y) (pageHeight Y) where
  contDiff_r a := (Complex.imCLM.contDiff.comp (h.contDiff a)).exp
  contDiff_z a := Complex.reCLM.contDiff.comp (h.contDiff a)
  pos _ _ := Real.exp_pos _
  inj θ a b hr hz := h.injective θ a b (Complex.ext hz (Real.exp_injective hr))
  shift_r a θ := by simp only [pageRadius, h.shift]
  shift_z a θ := by simp only [pageHeight, h.shift]

/-- Homotopic loops in the plane are homotopic configurations on the page. -/
theorem PlaneHomotopic.confHomotopic (h : PlaneHomotopic π Y Y') :
    ConfHomotopic π (pageRadius Y) (pageHeight Y) (pageRadius Y') (pageHeight Y') := by
  obtain ⟨H, hs, hl, rfl, rfl⟩ := h
  exact ⟨fun u => pageRadius (H u), fun u => pageHeight (H u),
    fun a => (Complex.imCLM.contDiff.comp (hs a)).exp,
    fun a => Complex.reCLM.contDiff.comp (hs a), fun u hu => (hl u hu).isConfLoop,
    rfl, rfl, rfl, rfl⟩

/-- Homotopy of loops is symmetric. -/
theorem PlaneHomotopic.symm (h : PlaneHomotopic π Y Y') : PlaneHomotopic π Y' Y := by
  obtain ⟨H, hs, hl, h0, h1⟩ := h
  refine ⟨fun u => H (1 - u), fun a => (hs a).comp (f := fun p : ℝ × ℝ => (1 - p.1, p.2))
    ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd), fun u hu => hl _ ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [hu.2]
  · linarith [hu.1]
  · simpa using h1
  · simpa using h0

/-- The first end of a homotopy is a loop. -/
theorem PlaneHomotopic.isPlaneLoop_left (h : PlaneHomotopic π Y Y') : IsPlaneLoop π Y := by
  obtain ⟨H, -, hl, rfl, -⟩ := h
  exact hl 0 ⟨le_rfl, zero_le_one⟩

/-- The second end of a homotopy is a loop. -/
theorem PlaneHomotopic.isPlaneLoop_right (h : PlaneHomotopic π Y Y') : IsPlaneLoop π Y' :=
  h.symm.isPlaneLoop_left

/-- The segment between two loops is a homotopy when it keeps the points apart. -/
theorem PlaneHomotopic.of_segment (h : IsPlaneLoop π Y) (h' : IsPlaneLoop π Y')
    (hne : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ θ a b,
      ((1 - u : ℝ) : ℂ) * Y a θ + (u : ℂ) * Y' a θ =
        ((1 - u : ℝ) : ℂ) * Y b θ + (u : ℂ) * Y' b θ → a = b) :
    PlaneHomotopic π Y Y' := by
  refine ⟨fun u a θ => ((1 - u : ℝ) : ℂ) * Y a θ + (u : ℂ) * Y' a θ, fun a => ?_,
    fun u hu => ⟨fun a => ?_, hne u hu, fun a θ => ?_⟩, ?_, ?_⟩
  · exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).mul
      ((h.contDiff a).comp contDiff_snd)).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul ((h'.contDiff a).comp contDiff_snd))
  · exact (contDiff_const.mul (h.contDiff a)).add (contDiff_const.mul (h'.contDiff a))
  · simp only [h.shift, h'.shift]
  · funext a θ
    simp
  · funext a θ
    simp

/-- The braid `β` on `n` strands is, up to conjugacy, read by a loop homotopic to `Y`. -/
def HasPlaneBraid (π : Equiv.Perm (Fin n)) (Y : Fin n → ℝ → ℂ) (β : BraidGroup n) : Prop :=
  ∃ (e : Fin n ≃ Fin n) (w : List (Fin (n - 1) × Bool)) (r z : Fin n → ℝ → ℝ),
    ConfHomotopic π (pageRadius Y) (pageHeight Y) r z ∧ ReadsOn r z w e 0 (2 * Real.pi) ∧
      IsConj (BraidGroup.mk n (FreeGroup.mk w)) β

variable {ρ : Equiv.Perm (Fin n)} {Z Z' : Fin n → ℝ → ℂ} {β β' : BraidGroup n}

/-- Every loop of points has a braid. -/
theorem IsPlaneLoop.exists_hasPlaneBraid (h : IsPlaneLoop ρ Z) :
    ∃ β, HasPlaneBraid ρ Z β := by
  obtain ⟨e, w, r, z, hh, hr⟩ :=
    h.isConfLoop.exists_confHomotopic_readsOn (Equiv.refl (Fin n))
  exact ⟨_, e, w, r, z, hh, hr, IsConj.refl _⟩

/-- A conjugate of a braid of a loop is again one of its braids. -/
theorem HasPlaneBraid.of_isConj (h : HasPlaneBraid ρ Z β) (hc : IsConj β β') :
    HasPlaneBraid ρ Z β' := by
  obtain ⟨e, w, r, z, hh, hr, hw⟩ := h
  exact ⟨e, w, r, z, hh, hr, hw.trans hc⟩

/-- The braid does not change under a homotopy. -/
theorem HasPlaneBraid.of_homotopic (h : HasPlaneBraid ρ Z β) (hh : PlaneHomotopic ρ Z Z') :
    HasPlaneBraid ρ Z' β := by
  obtain ⟨e, w, r, z, h1, h2, h3⟩ := h
  exact ⟨e, w, r, z, hh.symm.confHomotopic.trans h1, h2, h3⟩

/-- The braid of a loop is unique up to conjugacy. -/
theorem HasPlaneBraid.isConj (h : HasPlaneBraid ρ Z β) (h' : HasPlaneBraid ρ Z β') :
    IsConj β β' := by
  obtain ⟨e, w, r, z, h1, h2, h3⟩ := h
  obtain ⟨e', w', r', z', h1', h2', h3'⟩ := h'
  refine h3.symm.trans ((?_ : IsConj _ _).trans h3')
  rcases n with _ | m
  · rcases w with _ | ⟨a, _⟩
    · rcases w' with _ | ⟨a, _⟩
      · exact IsConj.refl _
      · exact a.1.elim0
    · exact a.1.elim0
  obtain ⟨R, T, hR, hT, hRT, rfl, rfl, rfl, rfl⟩ := h1.symm.trans h1'
  refine Holonomy.isConj_of_family (R := R) (Z := T) (π := ρ) (fun a => (hR a).continuous)
    (fun a => (hT a).continuous) (fun u hu θ _ a b hab => (hRT u hu).ne_or_ne θ hab)
    (fun u hu a => ?_) (fun u hu a => ?_) h2.holonomy h2'.holonomy
  · simpa using (hRT u hu).shift_r a 0
  · simpa using (hRT u hu).shift_z a 0

/-- Two loops which read one word in the same slots are homotopic. -/
theorem confHomotopic_of_readsOn {π : Equiv.Perm A} {r z r' z' : A → ℝ → ℝ}
    (hc : IsConfLoop π r z) (hc' : IsConfLoop π r' z') {w : List (Fin (m - 1) × Bool)}
    {e : A ≃ Fin m} (h : ReadsOn r z w e 0 (2 * Real.pi))
    (h' : ReadsOn r' z' w e 0 (2 * Real.pi)) : ConfHomotopic π r z r' z' :=
  let ⟨_, hΦ, hΦs, hh⟩ := h.confHomotopic hc hc' h'
  hh.trans (ConfHomotopic.comp_reparam hc' hΦ hΦs).symm

/-- A loop with the braid `β` is, the strands relabelled, homotopic to a closed braid of a
conjugate of `β`. -/
theorem HasPlaneBraid.exists_confHomotopic_strandPos (h : HasPlaneBraid ρ Z β) :
    ∃ (e : Fin n ≃ Fin n) (w : List (Fin (n - 1) × Bool)),
      IsConj (BraidGroup.mk n (FreeGroup.mk w)) β ∧ (e.symm.trans ρ).trans e = strandPerm w ∧
        ConfHomotopic (strandPerm w) (pageRadius fun a => Z (e.symm a))
          (pageHeight fun a => Z (e.symm a)) (fun a θ => (ClosedBraid.strandPos w a θ).1)
          fun a θ => (ClosedBraid.strandPos w a θ).2 := by
  obtain ⟨e, w, r, z, hh, hr, hw⟩ := h
  have hh₁ := hh.relabel e
  have hr₁ := hr.relabel e
  rw [Equiv.symm_trans_self] at hr₁
  have hc₁ := hh₁.isConfLoop_right
  have hperm : (e.symm.trans ρ).trans e = strandPerm w := by
    ext a
    have h1 := ReadsOn.monodromy_eq hc₁ hr₁ a
    have h2 := ReadsOn.monodromy_eq (ClosedBraid.isConfLoop_strandPos w)
      (ClosedBraid.readsOn_strandPos w) a
    rw [Equiv.refl_apply] at h1 h2
    rw [h1, h2]
  rw [hperm] at hh₁ hc₁
  exact ⟨e, w, hw, hperm, hh₁.trans (confHomotopic_of_readsOn hc₁
    (ClosedBraid.isConfLoop_strandPos w) hr₁ (ClosedBraid.readsOn_strandPos w))⟩

/-- A link swept by a loop of points is a closure of its braid. -/
theorem HasPlaneBraid.isClosure (h : HasPlaneBraid ρ Z β)
    {f : Fin m → Fin n} (hf : ∀ a, ∃! c : Fin m, ρ.SameCycle (f c) a)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : ∀ c t, L c t = ClosedBraid.cyl
      (pageRadius Z (f c) (Function.minimalPeriod ρ (f c) * t),
        pageHeight Z (f c) (Function.minimalPeriod ρ (f c) * t))
      (Function.minimalPeriod ρ (f c) * t)) :
    IsClosure β L := by
  obtain ⟨e, w, hw, hperm, hall⟩ := h.exists_confHomotopic_strandPos
  have hf₁ : ∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (e (f c)) k := fun k => by
    obtain ⟨c, hc1, hc2⟩ := hf (e.symm k)
    rw [← hperm]
    exact ⟨c, (sameCycle_conj_iff e ρ _ _).2 hc1,
      fun c' hc' => hc2 c' ((sameCycle_conj_iff e ρ _ _).1 hc')⟩
  have hper : ∀ c, Function.minimalPeriod (strandPerm w) (e (f c)) =
      Function.minimalPeriod ρ (f c) := fun c => by
    rw [← hperm]
    exact minimalPeriod_conj e ρ (f c)
  have hcb := ClosedBraid.isClosedBraid_closedBraid w (fun c => e (f c)) hf₁
  have hiso : L.IsotopicB (ClosedBraid.closedBraid w (fun c => e (f c)) hf₁) := by
    refine ClosedBraid.isotopic_of_confHomotopic hall (fun c => e (f c)) hf₁ L _ (fun c t => ?_)
      (fun c t => ?_)
    · rw [hL, hper]
      simp only [pageRadius, pageHeight, Equiv.symm_apply_apply]
    · rw [ClosedBraid.closedBraid_apply]
  have hw' : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) L := ⟨w, _, rfl, hcb, hiso.symm⟩
  obtain ⟨γ, hγ⟩ := isConj_iff.1 hw
  rw [← hγ]
  exact hw'.conj γ

end SkeinStructure.PlaneCurve
