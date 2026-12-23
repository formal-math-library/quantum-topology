import Canon.Clasper.StringLinkHomotopy
import Canon.Lemmas.Clasper.FigureEight
import Canon.Published2.HomotopicLinks

/-!
# Tests for homotopic links

The relation agrees with the homotopy of curve systems of the library and with homotopical
triviality of string links. It is an equivalence relation, coarser than ambient isotopy: in a vector
space all closed links with the same number of components are homotopic. Knots in different
components of a manifold are not.
-/

namespace Published2.HomotopicLinks.Sanity

open Clasper Set
open scoped Manifold unitInterval ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}
  {P : Fin a × Bool → M}

/-- Pushing the middle of an arc of the line along the line is a homotopy. -/
theorem isHomotopy_push : IsHomotopy (c := 0) (fun e : Fin 1 × Bool => if e.2 then (1 : ℝ) else 0)
    fun s => Sum.elim (fun q => q.2 + s * (q.2 * (1 - q.2))) fun q => q.2 := by
  refine ⟨continuous_prod_curveParam (fun i => ?_) fun j => j.elim0, fun s i => ?_, fun s i => ?_,
    fun s j => j.elim0⟩
  · exact (continuous_subtype_val.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_subtype_val.comp continuous_snd).mul
          (continuous_const.sub (continuous_subtype_val.comp continuous_snd))))
  · simp
  · simp

/-- Moving the first end point is no homotopy. -/
theorem not_isHomotopy_start (c : ℕ) :
    ¬ IsHomotopy (c := c) (fun e : Fin 1 × Bool => if e.2 then (1 : ℝ) else 0)
      fun s => Sum.elim (fun q => q.2 + s * (1 - q.2)) fun _ => 0 := fun h => by
  simpa using h.start 1 0

/-- Moving the second end point is no homotopy. -/
theorem not_isHomotopy_finish (c : ℕ) :
    ¬ IsHomotopy (c := c) (fun e : Fin 1 × Bool => if e.2 then (1 : ℝ) else 0)
      fun s => Sum.elim (fun q => q.2 + s * q.2) fun _ => 0 := fun h => by
  simpa using h.finish 1 0

/-- A closed curve must not be cut open. -/
theorem not_isHomotopy_open (P : Fin 0 × Bool → ℝ) :
    ¬ IsHomotopy (c := 1) P fun s => Sum.elim (fun _ => 0) fun q => s * q.2 := fun h => by
  simpa using h.periodic 1 0 0

/-- A jump is no homotopy. -/
theorem not_isHomotopy_jump (P : Fin 0 × Bool → ℝ) :
    ¬ IsHomotopy (c := 1) P fun s _ => if s = 0 then 0 else 1 := fun h => by
  have h1 : Continuous fun s : I => if s = 0 then (0 : ℝ) else 1 :=
    h.continuous.comp (continuous_id.prodMk (continuous_const (y := .inr (0, 0))))
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge h1 (c := 1 / 2) ⟨0, by simp⟩
    ⟨1, by rw [if_neg one_ne_zero]; norm_num⟩
  dsimp only at hs
  split_ifs at hs <;> norm_num at hs

/-- Links are homotopic exactly when their curve systems are. -/
theorem homotopic_iff_curveHomotopic (γ γ' : Link J M P c) :
    Homotopic γ γ' ↔ CurveHomotopic γ.curves γ'.curves := by
  constructor
  · rintro ⟨h, hh, h0, h1⟩
    refine ⟨fun s => h (projIcc 0 1 zero_le_one s), ?_, by simpa using h0, by simpa using h1,
      fun s i => ?_, fun s x y hxy => ?_⟩
    · exact hh.continuous.comp
        (((continuous_projIcc (h := zero_le_one)).comp continuous_fst).prodMk continuous_snd)
    · rw [← h0]
      exact ⟨(hh.start _ i).trans (hh.start 0 i).symm, (hh.finish _ i).trans (hh.finish 0 i).symm⟩
    · rcases x with x | ⟨j, t⟩ <;> rcases y with y | ⟨j', t'⟩
      · rw [sameParam_inl_inl.1 hxy]
      · exact absurd hxy not_sameParam_inl_inr
      · exact absurd hxy not_sameParam_inr_inl
      · obtain ⟨h1, n, hn⟩ := sameParam_inr_inr.1 hxy
        obtain rfl : j = j' := h1
        have hp : Function.Periodic (fun t => h (projIcc 0 1 zero_le_one s) (.inr (j, t)))
          (2 * Real.pi) := hh.periodic _ j
        rw [show t = t' + n * (2 * Real.pi) by rw [← hn]; ring]
        exact hp.int_mul n t'
  · rintro ⟨h, hc, h0, h1, he, hs⟩
    refine ⟨fun s => h s, ⟨?_, fun s i => ?_, fun s i => ?_, fun s j t => ?_⟩, h0, h1⟩
    · exact hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    · exact (he s i).1.trans (γ.arc_zero i)
    · exact (he s i).2.trans (γ.arc_one i)
    · exact hs _ _ _ (sameParam_add_two_pi j t)

/-- Homotopy of links is an equivalence relation. -/
theorem equivalence_homotopic : Equivalence (Homotopic : Link J M P c → Link J M P c → Prop) :=
  ⟨fun γ => (homotopic_iff_curveHomotopic γ γ).2
      (.refl γ.continuous_curves fun _ _ => γ.curves_eq_of_sameParam),
    fun h => (homotopic_iff_curveHomotopic _ _).2 ((homotopic_iff_curveHomotopic _ _).1 h).symm,
    fun h h' => (homotopic_iff_curveHomotopic _ _).2
      (((homotopic_iff_curveHomotopic _ _).1 h).trans ((homotopic_iff_curveHomotopic _ _).1 h'))⟩

/-- Links related by an ambient isotopy are homotopic. -/
theorem homotopic_of_equivalent {γ γ' : Link J M P c} (h : γ.Equivalent γ') : Homotopic γ γ' :=
  (homotopic_iff_curveHomotopic _ _).2 h.curveHomotopic

/-- All closed links in a vector space with the same number of components are homotopic. -/
theorem homotopic_of_normedSpace {P : Fin 0 × Bool → E} (γ γ' : Link 𝓘(ℝ, E) E P c) :
    Homotopic γ γ' :=
  (homotopic_iff_curveHomotopic _ _).2 (Link.curveHomotopic_of_normedSpace γ γ')

/-- The same knot in two copies of space: the two knots in the disjoint union are not homotopic. -/
theorem not_homotopic_inl_inr :
    ¬ Homotopic (J := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3))
      (P := fun e : Fin 0 × Bool => e.1.elim0)
      (Link.ofLink (linkInl (figureEightKnot 1 one_ne_zero).toLink))
      (Link.ofLink (linkInr (figureEightKnot 1 one_ne_zero).toLink)) := fun h =>
  not_curveHomotopic_of_isLeft_of_isRight (.inr (0, 0)) rfl rfl
    ((homotopic_iff_curveHomotopic _ _).1 h)

/-- A string link is homotopically trivial exactly when it is homotopic to the vertical arcs. -/
theorem homotopic_vertical_iff {n : ℕ} {x : Fin n → M} (γ γ₀ : StringLink J x)
    (h₀ : ∀ i t, γ₀.arc i t = (x i, t)) : Homotopic γ γ₀ ↔ γ.IsHomotopicallyTrivial := by
  constructor
  · rintro ⟨h, hh, h0, h1⟩ i
    refine ⟨fun p => h p.1 (.inl (i, p.2)), ?_, fun t => congrFun h0 _, fun t => ?_, fun s =>
      ⟨hh.start s i, hh.finish s i⟩⟩
    · exact hh.continuous.comp (continuous_fst.prodMk
        (continuous_inl.comp (continuous_const.prodMk continuous_snd)))
    · exact (congrFun h1 _).trans (h₀ i t)
  · intro h
    choose F hF h0 h1 he using h
    refine ⟨fun s => Sum.elim (fun q => F q.1 (s, q.2)) fun q => q.1.elim0, ⟨?_, fun s i =>
      (he i s).1, fun s i => (he i s).2, fun s j => j.elim0⟩, ?_, ?_⟩
    · exact continuous_prod_curveParam hF fun j => j.elim0
    · funext q
      rcases q with ⟨i, t⟩ | ⟨j, t⟩
      · exact h0 i t
      · exact j.elim0
    · funext q
      rcases q with ⟨i, t⟩ | ⟨j, t⟩
      · exact (h1 i t).trans (h₀ i t).symm
      · exact j.elim0

end Published2.HomotopicLinks.Sanity
