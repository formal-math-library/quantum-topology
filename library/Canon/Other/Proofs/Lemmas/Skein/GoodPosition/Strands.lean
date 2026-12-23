import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Bands
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.EmbeddedFamily

/-!
# The strands of a tangle and their coordinates over a band

The loops and the arcs of a tangle are treated as strands, with their times and inner times. Where
a strand runs over a band, its velocity and the independence of its framing are read in the
coordinates of the band.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ}

variable (F) in
/-- Strands numbered as `n` loops followed by `m` arcs. -/
abbrev Strands (n m : ℕ) : Type _ := Fin n ⊕ Fin m → ℝ → FramedPoint F

/-- The times of a strand: all for a loop, the unit interval for an arc. -/
def times : Fin n ⊕ Fin m → Set ℝ := Sum.elim (fun _ => univ) fun _ => Icc 0 1

/-- The times of a strand away from the ends. -/
def innerTimes : Fin n ⊕ Fin m → Set ℝ := Sum.elim (fun _ => univ) fun _ => Ioo 0 1

/-- Two strand parameters are one point: equal strands, and times equal up to the period. -/
def SameTime (c : Fin n ⊕ Fin m) (s : ℝ) (c' : Fin n ⊕ Fin m) (s' : ℝ) : Prop :=
  c = c' ∧ ∃ k : ℤ, s' = s + k ∧ (c.isRight → k = 0)

/-- A parameter is the same point as itself. -/
lemma SameTime.refl (c : Fin n ⊕ Fin m) (s : ℝ) : SameTime c s c s :=
  ⟨rfl, 0, by simp, fun _ => rfl⟩

/-- Inner times are times. -/
lemma innerTimes_subset_times (c : Fin n ⊕ Fin m) : innerTimes c ⊆ times c := by
  cases c
  exacts [subset_rfl, Ioo_subset_Icc_self]

/-- The inner times form an open set. -/
lemma isOpen_innerTimes (c : Fin n ⊕ Fin m) : IsOpen (innerTimes c) := by
  cases c
  exacts [isOpen_univ, isOpen_Ioo]

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- Strands are a tangle. -/
def IsTangle (γ : Strands F n m) : Prop :=
  IsTangleBand (fun i => γ (.inl i)) fun i => γ (.inr i)

/-- The strands of a tangle. -/
def Tangle.strands (T : Tangle F) : Strands F T.numLoops T.numArcs := Sum.elim T.loop T.arc

/-- The strands of a tangle are a tangle. -/
lemma Tangle.isTangle_strands (T : Tangle F) : IsTangle T.strands := T.isTangleBand

namespace IsTangle

variable {γ : Strands F n m} (h : IsTangle γ) {c c' : Fin n ⊕ Fin m} {s s' : ℝ}
include h

/-- Points of the strands coincide only at one point of the tangle. -/
lemma sameTime_of_proj_eq (hs : s ∈ times c) (hs' : s' ∈ times c')
    (he : (γ c s).proj = (γ c' s').proj) : SameTime c s c' s' := by
  rcases c with i | i <;> rcases c' with j | j
  · obtain ⟨rfl, k, hk⟩ := h.loops.injective i j s s' he
    exact ⟨rfl, k, hk, fun h' => by simp at h'⟩
  · exact absurd he (h.disjoint i j s s' hs')
  · exact absurd he.symm (h.disjoint j i s' s hs)
  · obtain ⟨rfl, rfl⟩ := h.injective i j s hs s' hs' he
    exact .refl _ _

/-- A strand is smooth away from the ends. -/
lemma contMDiffAt (hs : s ∈ innerTimes c) :
    ContMDiffAt 𝓘(ℝ) thickeningModel.tangent ∞ (γ c) s := by
  rcases c with i | i
  · exact h.loops.smooth i s
  · exact (h.smooth i).contMDiffAt (Icc_mem_nhds hs.1 hs.2)

/-- A time of a strand over an interior point of the surface is an inner time. -/
lemma mem_innerTimes (hs : s ∈ times c) (hi : (𝓡∂ 2).IsInteriorPoint (γ c s).proj.1) :
    s ∈ innerTimes c := by
  rcases c with i | i
  · trivial
  · have hb : ∀ b, s = endTime b → False := fun b e =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi (e ▸ h.end_boundary i b)
    exact ⟨hs.1.lt_of_ne fun e => hb false e.symm, hs.2.lt_of_ne fun e => hb true e⟩

/-- The heights of a tangle lie in the unit interval. -/
lemma height_mem (hs : s ∈ times c) : (γ c s).proj.2 ∈ Ioo (0 : ℝ) 1 := by
  rcases c with i | i
  · exact h.loop_height i s
  · exact h.arc_height i s hs

/-- Equal parameters give equal framed points. -/
lemma eq_of_sameTime (he : SameTime c s c' s') : γ c' s' = γ c s := by
  obtain ⟨rfl, k, rfl, hk⟩ := he
  rcases c with i | i
  · simpa using (h.loops.periodic i).int_mul k s
  · simp [hk rfl]

/-- The framing is nowhere tangent, away from the ends. -/
lemma independent (hs : s ∈ innerTimes c) : LinearIndependent ℝ
    ![curveVelocity thickeningModel (fun u => (γ c u).proj) s, (γ c s).2] := by
  rcases c with i | i
  · exact h.loops.independent i s
  · have := h.independent i s (Ioo_subset_Icc_self hs)
    rwa [arcVelocity, mfderivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)] at this

end IsTangle

section Curve

variable (b : LevelBand F) {γ : ℝ → FramedPoint F} {s : ℝ}

/-- A smooth curve of framed points over a band has smooth coordinates. -/
lemma LevelBand.contDiffAt_coords_comp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P → FramedPoint F} {p : P} (hg : ContMDiffAt 𝓘(ℝ, P) thickeningModel.tangent ∞ g p)
    (hp : (g p).proj.1 ∈ b.range) : ContDiffAt ℝ ∞ (fun q => b.coords (g q)) p :=
  contMDiffAt_iff_contDiffAt.1 ((b.contMDiffAt_coords hp).comp p hg)

/-- The derivative of the coordinates of a curve is the velocity in the coordinates. -/
lemma LevelBand.mfderiv_thickInv_curveVelocity
    (hγ : ContMDiffAt 𝓘(ℝ) thickeningModel.tangent ∞ γ s) (hs : (γ s).proj.1 ∈ b.range) :
    mfderiv thickeningModel 𝓘(ℝ, ℝ × ℂ) b.thickInv (γ s).proj
        (curveVelocity thickeningModel (fun u => (γ u).proj) s) =
      deriv (fun u => (b.coords (γ u)).1) s := by
  have hd : MDifferentiableAt 𝓘(ℝ) thickeningModel (fun u => (γ u).proj) s :=
    (contMDiffAt_proj_comp hγ).mdifferentiableAt (by simp)
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv,
    show (fun u => (b.coords (γ u)).1) = b.thickInv ∘ fun u => (γ u).proj from rfl,
    mfderiv_comp s ((b.contMDiffAt_thickInv hs).mdifferentiableAt (by simp)) hd]
  rfl

/-- Over a band, the framing is nowhere tangent exactly when this holds in the coordinates. -/
lemma LevelBand.linearIndependent_curve_iff
    (hγ : ContMDiffAt 𝓘(ℝ) thickeningModel.tangent ∞ γ s) (hs : (γ s).proj.1 ∈ b.range) :
    LinearIndependent ℝ ![deriv (fun u => (b.coords (γ u)).1) s, (b.coords (γ s)).2] ↔
      LinearIndependent ℝ
        ![curveVelocity thickeningModel (fun u => (γ u).proj) s, (γ s).2] := by
  rw [← b.mfderiv_thickInv_curveVelocity hγ hs]
  exact b.linearIndependent_coords_iff hs _ _

end Curve

end Canon.Skein
