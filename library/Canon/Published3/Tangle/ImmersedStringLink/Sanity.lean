import Canon.Published3.Tangle.ImmersedStringLink
import Canon.Lemmas.Tangle.OfStrands
import Canon.Tangle.SingularStringLink

/-!
# Tests of immersed string links

* The strings of a singular string link form an immersed string link, and string links are the
  immersed ones without multiple points.
* Two vertical strings that coincide form an immersed string link.
* A string that starts with velocity zero, one that leaves the box through its side, and one that
  runs upwards do not.
-/

namespace Published3

open Set TangleB
open scoped ContDiff

section General

variable {n k : ℕ} {p : Fin n → ℝ}

/-- Property. The strings of a singular string link form an immersed string link. -/
theorem isImmersedStringLink_singular (K : SingularStringLink p k) :
    IsImmersedStringLink p K.height K.strand :=
  ⟨K.strand_contDiff, K.strand_deriv_ne_zero, K.strand_zero, K.strand_one, K.strand_mem_openBox⟩

/-- Link. The string links over given points in the box of height `h` are the immersed ones whose
strings have no multiple points and no points in common. -/
theorem exists_isStringLink_iff {h : ℝ} (hh : 0 < h) (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (γ : Fin n → ℝ → ℝ × ℝ × ℝ) :
    (∃ T : TangleB n 0, T.IsStringLink p ∧ T.height = h ∧ T.arc = γ) ↔
      IsImmersedStringLink p h γ ∧ ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        γ i s = γ j t → i = j ∧ s = t := by
  constructor
  · rintro ⟨T, hT, rfl, rfl⟩
    exact ⟨⟨T.arc_contDiff, T.arc_deriv_ne_zero, fun i => (hT.2 i).1, fun i => (hT.2 i).2,
      fun i t ht => hT.1 ▸ T.arc_mem_openBox i t ht⟩, T.arc_injective⟩
  · rintro ⟨hγ, hinj⟩
    refine ⟨ofStrands 1 h one_pos hh γ hγ.contDiff hγ.deriv_ne_zero hinj hγ.mem_openBox
      (fun i => ?_) (fun i => ?_), ⟨rfl, fun i => ⟨hγ.zero i, hγ.one i⟩⟩, rfl, rfl⟩
    · rw [hγ.zero i]
      exact ⟨(hp i).1, (hp i).2, rfl, Or.inr rfl⟩
    · rw [hγ.one i]
      exact ⟨(hp i).1, (hp i).2, rfl, Or.inl rfl⟩

end General

/-- Example. Two vertical strings over one point, which coincide, form an immersed string link. -/
theorem isImmersedStringLink_vertical :
    IsImmersedStringLink (fun _ : Fin 2 => 1 / 2) 1 fun _ t => (1 / 2, 0, 1 - t) := by
  refine ⟨fun _ => by fun_prop, fun _ t _ h => ?_, fun _ => by norm_num, fun _ => by norm_num,
    fun _ t ht => ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩⟩
  · have h1 : HasDerivAt (fun t : ℝ => ((1 / 2 : ℝ), (0 : ℝ), 1 - t)) (0, 0, -1) t :=
      (hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk ((hasDerivAt_id t).const_sub 1))
    rw [h1.deriv] at h
    have h2 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) h
    norm_num at h2
  · exact sub_pos.2 ht.2
  · exact sub_lt_self 1 ht.1

/-- Non-example. A vertical string that starts with velocity zero is not regular. -/
theorem not_isImmersedStringLink_stop :
    ¬ IsImmersedStringLink (fun _ : Fin 1 => 1 / 2) 1 fun _ t => (1 / 2, 0, 1 - t ^ 2) := by
  intro h
  refine h.deriv_ne_zero 0 0 (by norm_num) ?_
  have h1 : HasDerivAt (fun t : ℝ => ((1 / 2 : ℝ), (0 : ℝ), 1 - t ^ 2)) (0, 0, -(2 * 0)) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      (by simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_sub 1))
  rw [h1.deriv]
  norm_num

/-- Non-example. A string that leaves the box through its side. -/
theorem not_isImmersedStringLink_side :
    ¬ IsImmersedStringLink (fun _ : Fin 1 => 1 / 2) 1 fun _ t =>
      (1 / 2 + 4 * t * (1 - t), 0, 1 - t) := by
  intro h
  have h1 := (h.mem_openBox 0 (1 / 2) (by norm_num)).2.1
  norm_num at h1

/-- Non-example. A vertical string that runs upwards. -/
theorem not_isImmersedStringLink_up :
    ¬ IsImmersedStringLink (fun _ : Fin 1 => 1 / 2) 1 fun _ t => (1 / 2, 0, t) := by
  intro h
  have h1 := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (h.zero 0)
  norm_num at h1

end Published3
