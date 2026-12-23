import Canon.Other.Proofs.Lemmas.Manifold.Loop.CycleClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BorderedEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Spider
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.EulerChar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HoleCut
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SurfaceType
import Canon.Other.Proofs.Manifold.Surface.BoundingPair

/-!
# The two curves across a hole

The two curves across a hole of the standard surface are homologous, and each side of the vertical
plane through the hole is a surface with two boundary circles: the Euler characteristics of the
sides add up to that of the surface.

## Main results

* `Canon.StandardSurface.genus_holeSide`: the genera of the two sides add up to `g - 1`;
* `Canon.StandardSurface.loopCycleClass_arcBand`: the class of a curve across a hole.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g k : ℕ}

/-- The core of a band of a side is the curve across the hole. -/
theorem range_sideBand_zero (τ s : Bool) :
    (range fun θ : ℝ => sideBand g k τ s (θ, 0)) = range fun θ : ℝ => arcBand g k s (θ, 0) := by
  simp [sideBand]

/-- A half has two boundary circles. -/
theorem boundaryComponents_holeSide (hk : k < g) (τ : Bool) :
    Nonempty (ConnectedComponents (manifoldBoundary 2 (holeSide g k τ)) ≃ Fin 2) := by
  have : SecondCountableTopology (Surface g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (Surface g)
  have hD := bandDomain_holeSide (g := g) hk τ
  set B := manifoldBoundary 2 (holeSide g k τ)
  have hB : ∀ x : B, ∃ s θ, sideBand g k τ s (θ, 0) = (x.1.1 : Surface g) := fun x =>
    (hD.mem_manifoldBoundary_iff x.1).1 x.2
  have hcoord : ∀ s θ, 0 < sign s * incl (sideBand g k τ s (θ, 0)) 1 := fun s θ =>
    (arcBand_coord hk s _).2
  let f : B → Bool := fun x => decide (0 < incl x.1.1 1)
  have hval : ∀ s θ (x : B), sideBand g k τ s (θ, 0) = (x.1.1 : Surface g) → f x = s := by
    intro s θ x hx
    have := hcoord s θ
    rw [hx] at this
    cases s <;> simp [f, sign] at this ⊢ <;> linarith
  let mk : Bool → ℝ → B := fun s θ =>
    ⟨⟨sideBand g k τ s (θ, 0), (hD.mem_iff s _).2 le_rfl⟩,
      (hD.mem_manifoldBoundary_iff _).2 ⟨s, θ, rfl⟩⟩
  have hfmk : ∀ s θ, f (mk s θ) = s := fun s θ => hval s θ _ rfl
  have hy : Continuous fun x : B => incl x.1.1 1 :=
    (continuous_incl_apply 1).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hf : Continuous f := by
    have hset : f ⁻¹' {true} = (fun x : B => incl x.1.1 1) ⁻¹' Ioi 0 := by ext x; simp [f]
    have hne : ∀ x : B, incl x.1.1 1 ≠ 0 := fun x => by
      obtain ⟨s, θ, hx⟩ := hB x
      have := hcoord s θ
      rw [hx] at this
      exact fun h => by simp [h] at this
    rw [continuous_discrete_rng]
    rintro (_ | _)
    · have : f ⁻¹' {false} = (fun x : B => incl x.1.1 1) ⁻¹' Iio 0 := by
        ext x
        simp only [f, mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, not_lt, mem_Iio]
        exact ⟨fun h => h.lt_of_ne (hne x), le_of_lt⟩
      rw [this]
      exact isOpen_Iio.preimage hy
    · rw [hset]
      exact isOpen_Ioi.preimage hy
  obtain ⟨e⟩ := nonempty_connectedComponents_equiv hf (fun s => ⟨mk s 0, hfmk s 0⟩) fun s => by
    have : f ⁻¹' {s} = range (mk s) := by
      ext x
      refine ⟨fun hx => ?_, ?_⟩
      · obtain ⟨s', θ, h⟩ := hB x
        obtain rfl : s' = s := (hval s' θ x h).symm.trans hx
        exact ⟨θ, Subtype.ext (Subtype.ext h)⟩
      · rintro ⟨θ, rfl⟩
        exact hfmk s θ
    rw [this]
    exact isPreconnected_range (((((isAnnularBand_sideBand hk τ s).contMDiff.continuous).comp
      (continuous_id.prodMk continuous_const)).subtype_mk _).subtype_mk _)
  exact ⟨e.trans finTwoEquiv.symm⟩

/-- A half is a surface with two boundary circles, of some genus. -/
theorem exists_isSurfaceOfType_holeSide (hk : k < g) (τ : Bool) :
    ∃ h, IsSurfaceOfType h 2 (holeSide g k τ) := by
  have : SecondCountableTopology (Surface g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (Surface g)
  have hc := isConnected_holeSide (g := g) hk τ
  have hor := (bandDomain_holeSide (g := g) hk τ).isOrientableManifold
    (StandardCollar.orientation g) hc.nonempty
  have : CompactSpace (holeSide g k τ) :=
    isCompact_iff_compactSpace.1 (isClosed_holeSide τ).isCompact
  have : ConnectedSpace (holeSide g k τ) := isConnected_iff_connectedSpace.1 hc
  obtain ⟨h, b, hS, -⟩ := hor.exists_isSurfaceOfType ⟨_, hc.nonempty.some_mem⟩
  obtain ⟨e⟩ := hS.boundaryComponents
  obtain ⟨e'⟩ := boundaryComponents_holeSide (g := g) hk τ
  obtain rfl : b = 2 := by simpa using Fintype.card_congr (e.symm.trans e')
  exact ⟨h, hS⟩

/-- The genera of the two halves add up to one less than the genus. -/
theorem genus_holeSide (hk : k < g) {h h' : ℕ} (hl : IsSurfaceOfType h 2 (holeSide g k false))
    (hr : IsSurfaceOfType h' 2 (holeSide g k true)) : h + h' + 1 = g := by
  have hD := bandDomain_holeSide (g := g) hk true
  have : SecondCountableTopology (Surface g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (Surface g)
  choose c hc hc' using fun s => (hD.isBand s).exists_isOpenEmbedding_circle
  let seam : (Circle ⊕ Circle) × ℝ → Surface g :=
    Sum.elim (c true) (c false) ∘ Homeomorph.sumProdDistrib
  have hdisj : Disjoint (range (c true)) (range (c false)) := by
    have key : ∀ s, range (c s) ⊆ range (arcBand g k s) := fun s => by
      rintro _ ⟨⟨z, t⟩, rfl⟩
      refine ⟨(Complex.arg (z : ℂ) / (2 * Real.pi), t), ?_⟩
      have := hc' s (Complex.arg (z : ℂ) / (2 * Real.pi)) t
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg] at this
      rw [this]
      simp [sideBand, sign]
    exact (disjoint_range_arcBand hk).mono (key true) (key false)
  have hopen : IsOpenEmbedding seam := by
    refine IsOpenEmbedding.comp ?_ Homeomorph.sumProdDistrib.isOpenEmbedding
    exact .of_continuous_injective_isOpenMap ((hc true).continuous.sumElim (hc false).continuous)
      ((hc true).injective.sumElim (hc false).injective fun a b hab =>
        disjoint_left.1 hdisj (mem_range_self a) (hab ▸ mem_range_self b))
      ((hc true).isOpenMap.sumElim (hc false).isOpenMap)
  have hcoord : ∀ p : (Circle ⊕ Circle) × ℝ,
      0 ≤ incl (seam p) 0 - holeAbscissa k ↔ 0 ≤ p.2 := fun p => by
    obtain ⟨z, t⟩ := p
    have key : ∀ s (z : Circle), 0 ≤ incl (c s (z, t)) 0 - holeAbscissa k ↔ 0 ≤ t := fun s z => by
      have := hc' s (Complex.arg (z : ℂ) / (2 * Real.pi)) t
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg] at this
      rw [this]
      simpa [holeSide, sign] using sideBand_mem_iff hk true s
        (Complex.arg (z : ℂ) / (2 * Real.pi), t)
    cases z with
    | inl z => exact key true z
    | inr z => exact key false z
  have hcoord' : ∀ p : (Circle ⊕ Circle) × ℝ,
      0 ≤ holeAbscissa k - incl (seam p) 0 ↔ p.2 ≤ 0 := fun p => by
    obtain ⟨z, t⟩ := p
    have key : ∀ s (z : Circle), 0 ≤ holeAbscissa k - incl (c s (z, t)) 0 ↔ t ≤ 0 := fun s z => by
      have := hc' s (Complex.arg (z : ℂ) / (2 * Real.pi)) t
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg] at this
      rw [this]
      simpa [holeSide, sideBand, sign] using sideBand_mem_iff hk false s
        (Complex.arg (z : ℂ) / (2 * Real.pi), -t)
    cases z with
    | inl z => exact key true z
    | inr z => exact key false z
  have hχ := HasEulerChar.of_seam (isClosed_holeSide (g := g) (k := k) false)
    (isClosed_holeSide (g := g) (k := k) true) (eq_univ_of_forall fun p => by
      rcases le_total (holeAbscissa k) (incl p 0) with h | h
      · exact Or.inr (by simpa [holeSide, sign] using h)
      · exact Or.inl (by simpa [holeSide, sign] using h))
    hopen (fun p => by simpa [holeSide, sign] using hcoord' p)
    (fun p => by simpa [holeSide, sign] using hcoord p) (fun p hp => by
      simp [holeSide, sign] at hp
      obtain ⟨s, θ, rfl⟩ := exists_arcBand_eq hk (le_antisymm hp.1 hp.2)
      refine ⟨((if s then Sum.inl else Sum.inr) (Circle.exp (2 * Real.pi * θ)), 0), ?_⟩
      have := hc' s θ 0
      simp [sideBand] at this
      cases s <;> exact this)
    (hl.hasEulerChar two_pos) (hr.hasEulerChar two_pos)
    (hasEulerChar_circle.sum hasEulerChar_circle)
  have := hχ.unique (hasEulerChar_surface g)
  simp only [surfaceEulerChar] at this
  omega

/-- The two crossings of the vertical plane of symmetry have one class, above and below. -/
theorem of_crossing_lower {l : ℕ} (hl : l ≤ g) :
    Abelianization.of (crossing g (true, false) (false, false) l) =
      Abelianization.of (crossing g (true, true) (false, true) l) := by
  induction l with
  | zero => rw [crossing_zero, crossing_zero]
  | succ l ih =>
    have h1 := congrArg Abelianization.of (crossing_mul_left (g := g) (k := l) hl)
    have h2 := congrArg Abelianization.of
      ((crossing_mul (g := g) (true, true) (false, true) (false, false) l).trans
        (crossing_mul (g := g) (true, true) (true, false) (false, false) l).symm)
    rw [map_mul, map_mul] at h1 h2
    rw [ih (by omega)] at h2
    set a := Abelianization.of (crossing g (true, true) (false, true) l)
    set f := Abelianization.of (crossing g (true, true) (true, false) l)
    set h := Abelianization.of (crossing g (false, true) (false, false) l)
    have hh : h = f := mul_left_cancel (h2.trans (mul_comm f a))
    rw [hh, mul_comm _ f] at h1
    exact mul_left_cancel h1

/-- The two crossings of the equator at a hole have one class, on either side. -/
theorem of_crossing_back (hk : k < g) :
    Abelianization.of (crossing g (false, true) (false, false) k) =
      Abelianization.of (crossing g (true, true) (true, false) k) := by
  have h := congrArg Abelianization.of
    ((crossing_mul (g := g) (true, true) (false, true) (false, false) k).trans
      (crossing_mul (g := g) (true, true) (true, false) (false, false) k).symm)
  rw [map_mul, map_mul, of_crossing_lower hk.le] at h
  exact mul_left_cancel (h.trans (mul_comm _ _))

/-- The class in singular homology of a loop that represents an element of the fundamental
group. -/
theorem exists_loopCycleClass_eq {X : Type} [TopologicalSpace X] {x₀ : X} {γ : ℝ → X}
    {u : FundamentalGroup X x₀} (h : LoopRepresents γ u) :
    ∃ ℓ : Path (γ 0) (γ 0), (∀ t : I, ℓ t = γ t) ∧
      loopCycleClass ℓ = hurewiczHom x₀ (abelianizedClass u) := by
  obtain ⟨ℓ, p, hℓ, rfl⟩ := h
  refine ⟨ℓ, hℓ, ?_⟩
  conv_lhs => rw [← loopCycleClass_conj p.symm ℓ, Path.symm_symm]
  rfl

/-- A loop running along the curve across a hole has the class of the crossing there. -/
theorem loopCycleClass_arcBand (hk : k < g) (s : Bool) {p : Surface g} (ℓ : Path p p)
    (hℓ : ∀ t : I, ℓ t = arcBand g k s ((t : ℝ), 0)) :
    loopCycleClass ℓ = hurewiczHom (base g) (abelianizedClass (arcLoop g k)) := by
  obtain rfl : p = arcBand g k s (0, 0) := ℓ.source.symm.trans (hℓ 0)
  obtain ⟨m, hm, hcl⟩ := exists_loopCycleClass_eq (loopRepresents_arcCurve hk s)
  have e : m = ℓ := Path.ext (funext fun t => (hm t).trans (hℓ t).symm)
  refine ((congrArg loopCycleClass e).symm.trans hcl).trans ?_
  refine congrArg (hurewiczHom (base g)) (congrArg Additive.ofMul ?_)
  have hs : crossing g (s, false) (s, true) k = (crossing g (s, true) (s, false) k)⁻¹ :=
    (switch_inv _ _).symm
  rw [hs, map_inv, arcLoop, map_inv]
  cases s
  · rw [of_crossing_back hk]
  · rfl

end Canon.StandardSurface

end
