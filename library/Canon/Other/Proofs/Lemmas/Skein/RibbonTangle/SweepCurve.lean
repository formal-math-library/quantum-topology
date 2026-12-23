import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Basic

/-!
# The strands of a tangle as curves in space

The speed of a strand is its derivative, closed strands are periodic, and a point of the strands
has one parameter.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (G : Tangle κ Coupon)

/-- The core of a strand is differentiable within its parameters. -/
lemma differentiableWithinAt_curve (e : G.Strand) {t : ℝ} (ht : t ∈ G.domain e) :
    DifferentiableWithinAt ℝ (G.curve e) (G.domain e) t := by
  refine MDifferentiableWithinAt.differentiableWithinAt ?_
  rcases e with i | i
  · exact (((Bundle.contMDiff_proj (IB := 𝓡 3)
      (TangentSpace (𝓡 3) : Space → Type _)).comp (G.isFramedLinkBand.smooth i)).mdifferentiable
      (by simp) t).mdifferentiableWithinAt
  · exact (((Bundle.contMDiff_proj (IB := 𝓡 3)
      (TangentSpace (𝓡 3) : Space → Type _)).comp_contMDiffOn (G.smooth_edge i)) t
      ht).mdifferentiableWithinAt (by simp)

/-- The speed of a strand is the derivative of its core. -/
lemma hasDerivWithinAt_curve (e : G.Strand) {t : ℝ} (ht : t ∈ G.domain e) :
    HasDerivWithinAt (G.curve e) (speed G e t) (G.domain e) t := by
  have h : speed G e t = derivWithin (G.curve e) (G.domain e) t := by
    show (mfderivWithin 𝓘(ℝ) (𝓡 3) (G.curve e) (G.domain e) t (1 : ℝ) : Space) = _
    rw [mfderivWithin_eq_fderivWithin]
    rfl
  rw [h]
  exact (differentiableWithinAt_curve G e ht).hasDerivWithinAt

/-- A coordinate of a strand has the coordinate of the speed as its derivative. -/
lemma hasDerivWithinAt_coord (e : G.Strand) (j : Fin 3) {t : ℝ} (ht : t ∈ G.domain e) :
    HasDerivWithinAt (fun u => G.curve e u j) (speed G e t j) (G.domain e) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_curve G e ht)

/-- A coordinate of a strand is continuous. -/
lemma continuousOn_coord (e : G.Strand) (j : Fin 3) :
    ContinuousOn (fun u => G.curve e u j) (G.domain e) :=
  fun _ ht => (hasDerivWithinAt_coord G e j ht).continuousWithinAt

/-- The core of a strand is continuous. -/
lemma continuousOn_curve (e : G.Strand) : ContinuousOn (G.curve e) (G.domain e) :=
  fun _ ht => (hasDerivWithinAt_curve G e ht).continuousWithinAt

/-- A closed strand with its framing repeats after every integer. -/
lemma band_add_int (i : Fin G.numLoops) (t : ℝ) (k : ℤ) :
    G.band (.inl i) (t + k) = G.band (.inl i) t := by
  show G.loop i (t + k) = G.loop i t
  simpa using ((G.isFramedLinkBand.periodic i).int_mul k) t

/-- The core of a closed strand repeats after every integer. -/
lemma curve_add_int (i : Fin G.numLoops) (t : ℝ) (k : ℤ) :
    G.curve (.inl i) (t + k) = G.curve (.inl i) t :=
  congrArg Bundle.TotalSpace.proj (band_add_int G i t k)

/-- The speed of a closed strand repeats after every integer. -/
lemma speed_add_int (i : Fin G.numLoops) (t : ℝ) (k : ℤ) :
    speed G (.inl i) (t + k) = speed G (.inl i) t := by
  have h1 : HasDerivAt (G.curve (.inl i)) (speed G (.inl i) (t + k)) (t + k) :=
    hasDerivWithinAt_univ.1 (hasDerivWithinAt_curve G (.inl i) (mem_univ _))
  have h2 : HasDerivAt (fun u => G.curve (.inl i) (u + k)) (speed G (.inl i) (t + k)) t :=
    h1.comp_add_const t k
  have h3 : HasDerivAt (G.curve (.inl i)) (speed G (.inl i) t) t :=
    hasDerivWithinAt_univ.1 (hasDerivWithinAt_curve G (.inl i) (mem_univ _))
  simp only [curve_add_int] at h2
  exact h2.unique h3

/-- The standard parameters of a strand are parameters. -/
lemma paramSet_subset (e : G.Strand) : paramSet G e ⊆ G.domain e := by
  rcases e with i | i
  exacts [subset_univ _, subset_rfl]

/-- Every parameter stands for a standard one, a whole number of periods away. -/
lemma exists_paramSet (e : G.Strand) {t : ℝ} (ht : t ∈ G.domain e) :
    ∃ t₀ ∈ paramSet G e, G.band e t₀ = G.band e t ∧ G.curve e t₀ = G.curve e t ∧
      speed G e t₀ = speed G e t ∧ ∃ k : ℤ, t₀ = t + k := by
  rcases e with i | i
  · refine ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_, ?_, ?_, -⌊t⌋, ?_⟩
    all_goals rw [show Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring]
    exacts [band_add_int G i t _, curve_add_int G i t _, speed_add_int G i t _]
  · exact ⟨t, ht, rfl, rfl, rfl, 0, by simp⟩

/-- A point of the strands has one standard parameter. -/
lemma curve_injOn {e e' : G.Strand} {t t' : ℝ} (ht : t ∈ paramSet G e) (ht' : t' ∈ paramSet G e')
    (h : G.curve e t = G.curve e' t') : e = e' ∧ t = t' := by
  rcases e with i | i <;> rcases e' with j | j
  · obtain ⟨rfl, k, hk⟩ := G.isFramedLinkBand.injective i j t t' h
    obtain ⟨h1, h2⟩ := ht
    obtain ⟨h3, h4⟩ := ht'
    have hlo : -1 < k := by
      have : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
      exact_mod_cast this
    have hhi : k < 1 := by
      have : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    obtain rfl : k = 0 := by omega
    exact ⟨rfl, by simpa using hk.symm⟩
  · exact absurd h (G.loop_ne_edge i j t t' ht')
  · exact absurd h.symm (G.loop_ne_edge j i t' t ht)
  · have := G.injOn_edge (x₁ := (i, t)) (x₂ := (j, t')) ht ht' h
    exact ⟨congrArg Sum.inr (congrArg Prod.fst this), congrArg Prod.snd this⟩

/-- A decorated point of the picture comes from a standard parameter, with the direction of the
speed. -/
lemma exists_of_mem_ribbons {d : RibbonPoint κ (𝓡 3) Space}
    (hd : d ∈ (RibbonPicture.ofGraph G).ribbons) :
    ∃ e, ∃ t ∈ paramSet G e, ∃ r : ℝ, 0 < r ∧ d.framed = G.band e t ∧
      d.framed.proj = G.curve e t ∧ (∀ j, coord j d.direction = r * speed G e t j) ∧
      d.colour = G.strandColour e := by
  obtain ⟨e, t, ht, r, hr, rfl⟩ := hd
  obtain ⟨t₀, ht₀, hb, hc, hs, -⟩ := exists_paramSet G e ht
  refine ⟨e, t₀, ht₀, r, hr, hb.symm, hc.symm, fun j => ?_, rfl⟩
  show EuclideanSpace.proj j (r • (speed G e t : Space)) = _
  rw [hs, map_smul, smul_eq_mul]
  rfl

/-- The ribbons of the picture cover the cores of the strands. -/
lemma mem_ribbonSet_iff {z : Space} :
    z ∈ (RibbonPicture.ofGraph G).ribbonSet ↔ ∃ e, ∃ t ∈ paramSet G e, G.curve e t = z := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨e, t, ht, -, -, -, h, -⟩ := exists_of_mem_ribbons G hd
    exact ⟨e, t, ht, h.symm⟩
  · rintro ⟨e, t, ht, rfl⟩
    exact ⟨_, ⟨e, t, paramSet_subset G e ht, 1, one_pos, rfl⟩, rfl⟩

/-- A tangle framed as in a drawing has all decorated points framed to the left. -/
lemma isFramedLeft_of_mem_ribbons (hleft : IsLeftFramed G) {d : RibbonPoint κ (𝓡 3) Space}
    (hd : d ∈ (RibbonPicture.ofGraph G).ribbons) : IsFramedLeft d := by
  obtain ⟨e, t, ht, r, hr, hb, -, hv, -⟩ := exists_of_mem_ribbons G hd
  obtain ⟨h2, hpos⟩ : coord 2 (G.band e t) = 0 ∧
      0 < speed G e t 0 * coord 1 (G.band e t) - speed G e t 1 * coord 0 (G.band e t) :=
    hleft e t (paramSet_subset G e ht)
  refine ⟨by rw [hb, h2], ?_⟩
  rw [hv, hv, hb]
  calc (0 : ℝ) < r * (speed G e t 0 * coord 1 (G.band e t) -
        speed G e t 1 * coord 0 (G.band e t)) := mul_pos hr hpos
    _ = _ := by ring

end Canon.Skein.RibbonTangle

end
