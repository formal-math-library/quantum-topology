/-
Tests of the smooth families of string tangles.
-/
import Canon.Knot.BalancedTangle.Sanity
import Canon.Published3.Tangle.StringFamily

/-!
# Smooth families of string tangles, tested

A family of string tangles with balanced ends is an isotopy of balanced tangles if the ends keep
their order, and every smooth family of balanced tangles without closed components arises. The ends
of the arcs stay in their discs, so a family consists of string links as soon as one member is a
string link.
-/

namespace Published3.StringFamilySanity

open Knot Knot.BalancedTangle Set
open scoped ContDiff

variable {n : ℕ} {A : ℝ → Fin n → ℝ → ℂ × ℝ}

/-- A smooth family of balanced tangles without closed components is a family of string tangles. -/
theorem of_balancedTangle (F : ℝ → BalancedTangle n 0)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2) :
    IsStringFamily fun u => (F u).arc where
  contDiff := hF
  deriv_ne_zero u := (F u).arc_deriv_ne_zero
  injective u := (F u).arc_injective
  mem_openCylinder u := (F u).arc_mem_openCylinder
  ends_mem u i := ⟨(F u).arc_zero_mem i, (F u).arc_one_mem i⟩
  transverse u i := ⟨(F u).arc_zero_transverse i, (F u).arc_one_transverse i⟩

/-- The ends of the arcs keep their heights. -/
theorem height_eq (hA : IsStringFamily A) (u v : ℝ) (i : Fin n) :
    (A u i 0).2 = (A v i 0).2 ∧ (A u i 1).2 = (A v i 1).2 := by
  have hc (t : ℝ) : Continuous fun u => (A u i t).2 :=
    continuous_snd.comp ((hA.contDiff i).continuous.comp (by fun_prop : Continuous fun u => (u, t)))
  exact ⟨BalancedTangleSanity.eq_of_zero_or_one (hc 0) (fun u => (hA.ends_mem u i).1.2) u v,
    BalancedTangleSanity.eq_of_zero_or_one (hc 1) (fun u => (hA.ends_mem u i).2.2) u v⟩

/-- If one member of a family of string tangles is a string link, all are. -/
theorem isStringLinkFamily_iff (u : ℝ) : IsStringLinkFamily A ↔
    IsStringFamily A ∧ ∀ i, (A u i 0).2 = 0 ∧ (A u i 1).2 = 1 :=
  ⟨fun h => ⟨h.1, h.2 u⟩, fun h => ⟨h.1, fun v i =>
    ⟨(height_eq h.1 v u i).1.trans (h.2 i).1, (height_eq h.1 v u i).2.trans (h.2 i).2⟩⟩⟩

/-- Two balanced tangles that are joined by a family of string tangles, in which the ends in each
disc keep their order from left to right, are isotopic. -/
theorem isotopic (T T' : BalancedTangle n 0) (hA : IsStringFamily A) (h0 : A 0 = T.arc)
    (h1 : A 1 = T'.arc)
    (hord : ∀ u v, ∀ i j, ∀ s ∈ ({0, 1} : Set ℝ), ∀ t ∈ ({0, 1} : Set ℝ),
      (A u i s).2 = (A u j t).2 →
        Precedes (A u i s).1 (A u j t).1 → Precedes (A v i s).1 (A v j t).1) :
    T.Isotopic T' := by
  let F : ℝ → BalancedTangle n 0 := fun u =>
    { arc := A u
      circle := fun j => j.elim0
      arc_contDiff := fun i => (hA.contDiff i).comp (contDiff_const.prodMk contDiff_id)
      circle_contDiff := fun j => j.elim0
      circle_periodic := fun j => j.elim0
      arc_deriv_ne_zero := hA.deriv_ne_zero u
      circle_deriv_ne_zero := fun j => j.elim0
      arc_injective := hA.injective u
      circle_injective := fun j => j.elim0
      arc_ne_circle := fun _ j => j.elim0
      arc_mem_openCylinder := hA.mem_openCylinder u
      circle_mem_openCylinder := fun j => j.elim0
      arc_zero_mem := fun i => (hA.ends_mem u i).1
      arc_one_mem := fun i => (hA.ends_mem u i).2
      arc_zero_transverse := fun i => (hA.transverse u i).1
      arc_one_transverse := fun i => (hA.transverse u i).2
      balanced := by
        refine (congrArg ncard (Set.ext fun p => ?_)).trans T.balanced
        obtain ⟨i, b⟩ := p
        cases b <;> simp [← h0, (height_eq hA u 0 i).1, (height_eq hA u 0 i).2] }
  exact .rel _ _ ⟨F, hA.contDiff, fun j => j.elim0, by simp [carrier, F, h0],
    by simp [carrier, F, h1], hord⟩

/-- Strings over points that move in the open disc without meeting. -/
theorem vertical (b : Fin n → ℝ → ℂ) (hb : ∀ i, ContDiff ℝ ∞ (b i)) (h1 : ∀ i u, ‖b i u‖ < 1)
    (hinj : ∀ u, Function.Injective fun i => b i u) :
    IsStringLinkFamily fun u i t => (b i u, t) :=
  ⟨of_balancedTangle (fun u => BalancedTangleSanity.vertical (fun i => b i u) (hinj u) fun i => h1 i u)
    fun i => ((hb i).comp contDiff_fst).prodMk contDiff_snd, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The crossing of two strands is a string link. Each string ends over the point at which the other
one begins. -/
theorem crossing : IsStringLinkFamily (fun _ => BalancedTangleSanity.crossing.arc) ∧
    ∀ i : Fin 2, (BalancedTangleSanity.crossing.arc i 1).1 =
      (BalancedTangleSanity.crossing.arc (1 - i) 0).1 := by
  refine ⟨⟨of_balancedTangle _ fun i =>
    (BalancedTangleSanity.crossing.arc_contDiff i).comp contDiff_snd, fun _ _ => ⟨rfl, rfl⟩⟩, ?_⟩
  norm_num [BalancedTangleSanity.crossing, BalancedTangleSanity.crossingPath, Fin.forall_fin_two]

/-- A cup and a cap at rest are a family of string tangles and not of string links. -/
theorem cupCap : IsStringFamily (fun _ => BalancedTangleSanity.cupCap.arc) ∧
    ¬ IsStringLinkFamily fun _ => BalancedTangleSanity.cupCap.arc :=
  ⟨of_balancedTangle _ fun i => (BalancedTangleSanity.cupCap.arc_contDiff i).comp contDiff_snd,
    fun h => BalancedTangleSanity.cupCap_properties.2.1 (h.2 0)⟩

/-- Two vertical strings that meet for `u = 0` are no family of string tangles. -/
theorem not_isStringFamily_of_meet : ¬ IsStringFamily fun u (i : Fin 2) t =>
    (((if i = 0 then Real.sin u / 2 else 0 : ℝ) : ℂ), t) := fun h => by
  have h1 := (h.injective 0 0 1 0 (by simp) 0 (by simp) (by simp)).1
  exact absurd h1 (by decide)

/-- An arc that is tangent to the bottom disc at its end is no string tangle. -/
theorem not_isStringFamily_of_tangent : ¬ IsStringFamily fun _ (_ : Fin 1) t =>
    (((t / 2 : ℝ) : ℂ), t ^ 2) := fun h => by
  refine (h.transverse 0 0).1 ?_
  have h1 := BalancedTangleSanity.hasDerivAt_pair (f := fun t : ℝ => ((t / 2 : ℝ) : ℂ))
    ((hasDerivAt_id' (0 : ℝ)).div_const 2).ofReal_comp (hasDerivAt_pow 2 (0 : ℝ))
  rw [h1]
  simp

/-- An arc that touches the wall of the cylinder is no string tangle. -/
theorem not_isStringFamily_of_wall : ¬ IsStringFamily fun _ (_ : Fin 1) t =>
    (((Real.sin (Real.pi * t) : ℝ) : ℂ), t) := fun h => by
  have h1 := (BalancedTangleSanity.mem_openCylinder.1
    (h.mem_openCylinder 0 0 (1 / 2) (by norm_num))).1
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h1
  simp at h1

/-- Vertical strings that run downwards are a family of string tangles and not of string links. -/
theorem downwards : IsStringFamily (fun _ (_ : Fin 1) t => ((0 : ℂ), 1 - t)) ∧
    ¬ IsStringLinkFamily fun _ (_ : Fin 1) t => ((0 : ℂ), 1 - t) := by
  have hd (t : ℝ) : deriv (fun t : ℝ => ((0 : ℂ), 1 - t)) t = (0, -1) :=
    BalancedTangleSanity.hasDerivAt_pair (hasDerivAt_const t 0) ((hasDerivAt_id' t).const_sub 1)
  refine ⟨⟨fun _ => contDiff_const.prodMk (contDiff_const.sub contDiff_snd), fun _ _ t _ => ?_,
    fun _ i j s _ t _ h => ⟨Subsingleton.elim i j, by simpa using h⟩, fun _ _ t ht => ?_, fun _ _ => ?_,
    fun _ _ => ?_⟩, fun h => by simpa using (h.2 0 0).1⟩
  · rw [hd]
    simp
  · exact BalancedTangleSanity.mem_openCylinder.2 ⟨by simp, by linarith [ht.2], by linarith [ht.1]⟩
  · simp [endDiscs]
  · rw [hd, hd]
    simp

end Published3.StringFamilySanity
