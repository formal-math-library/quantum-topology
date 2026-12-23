/-
Tests for the reversal of components of framed links and for unoriented framed links.
-/
import Canon.Published3.Knot.FramedReversal
import Canon.Knot.Framed.Sanity
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.SharedLemmasB.FramedLinkClasses
import Canon.Lemmas.Knot.Framed

/-!
# Tests for framed links with components reversed

The reversal keeps the framed points of the link and the self-linking numbers, turns the velocity
round and changes the sign of the linking numbers.  The framed Hopf link with one component
reversed is the same unoriented framed link, but another oriented one; unknots with different
framings differ also as unoriented framed links; and two framed links in space agree as unoriented
framed links exactly when they sweep out isotopic unions of annuli.
-/

namespace Published3.FramedLink.Sanity

open scoped Manifold ContDiff
open Knot Knot.FramedLink Knot.FramedLink.Sanity

section General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The points of a component together with their vectors of the field are the same before and
after a reversal. -/
theorem range_reorient (K : Knot.FramedLink F n) (ε : Fin n → Bool) (i : Fin n) :
    Set.range (fun t => ((reorient K ε).toFun i t, (reorient K ε).framing i t)) =
      Set.range fun t => (K.toFun i t, K.framing i t) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Link.flip (ε i) t, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨Link.flip (ε i) t, ?_⟩
    show (K.toFun i (Link.flip (ε i) (Link.flip (ε i) t)),
      K.framing i (Link.flip (ε i) (Link.flip (ε i) t))) = _
    rw [Link.flip_flip]

/-- A reversed component passes through its points with the opposite velocity. -/
theorem deriv_reorient_of_true (K : Knot.FramedLink F n) {ε : Fin n → Bool} {i : Fin n}
    (h : ε i = true) (t : ℝ) :
    deriv ((reorient K ε).toFun i) t = -deriv (K.toFun i) (-t) := by
  have e : (reorient K ε).toFun i = fun t => K.toFun i (-t) := by
    funext t
    show K.toFun i (Link.flip (ε i) t) = _
    rw [h, Link.flip_true]
  rw [e, deriv_comp_neg]

/-- A component that is not reversed keeps its parametrization and its field. -/
theorem reorient_of_false (K : Knot.FramedLink F n) {ε : Fin n → Bool} {i : Fin n}
    (h : ε i = false) :
    (reorient K ε).toFun i = K.toFun i ∧ (reorient K ε).framing i = K.framing i := by
  constructor
  · funext t
    show K.toFun i (Link.flip (ε i) t) = _
    rw [h, Link.flip_false]
  · funext t
    show K.framing i (Link.flip (ε i) t) = _
    rw [h, Link.flip_false]

/-- Two changes of the sign of the parameter, one after the other. -/
theorem flip_flip_eq_flip_xor (a b : Bool) (t : ℝ) :
    Link.flip a (Link.flip b t) = Link.flip (xor a b) t := by
  cases a <;> cases b <;> simp [Link.flip]

/-- Two reversals, one after the other, reverse the components that exactly one of them
reverses. -/
theorem reorient_reorient (K : Knot.FramedLink F n) (ε δ : Fin n → Bool) :
    reorient (reorient K ε) δ = reorient K fun i => xor (ε i) (δ i) := by
  refine eq_of_toFun_eq_of_framing_eq (fun i t => ?_) fun i t => ?_
  · exact congrArg (K.toFun i) (flip_flip_eq_flip_xor (ε i) (δ i) t)
  · exact congrArg (K.framing i) (flip_flip_eq_flip_xor (ε i) (δ i) t)

/-- To reverse no component changes nothing. -/
theorem reorient_false (K : Knot.FramedLink F n) : reorient K (fun _ => false) = K :=
  eq_of_toFun_eq_of_framing_eq (fun _ _ => rfl) fun _ _ => rfl

/-- The same components of isotopic framed links may be reversed. -/
theorem isotopic_reorient {K K' : Knot.FramedLink F n} (h : K.IsotopicB K') (ε : Fin n → Bool) :
    (reorient K ε).IsotopicB (reorient K' ε) := by
  obtain ⟨G, h1, h2, rfl, rfl⟩ := h
  have hf : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, Link.flip (ε i) p.2) := fun i =>
    contDiff_fst.prodMk ((contMDiff_iff_contDiff.1 (Link.contMDiff_flip (ε i))).comp contDiff_snd)
  exact ⟨fun u => reorient (G u) ε, fun i => (h1 i).comp (hf i), fun i => (h2 i).comp (hf i),
    rfl, rfl⟩

/-! ### Unoriented framed links -/

/-- Framed links that are equivalent as oriented framed links are equivalent as unoriented ones. -/
theorem unorientedEquivalent_of_equivalent {K K' : Knot.FramedLink F n} (h : K.Equivalent K') :
    UnorientedEquivalent K K' :=
  ⟨fun _ => false, by rwa [reorient_false]⟩

/-- A framed link is the same unoriented framed link as each of its reversals. -/
theorem unorientedEquivalent_reorient (K : Knot.FramedLink F n) (ε : Fin n → Bool) :
    UnorientedEquivalent K (reorient K ε) :=
  ⟨ε, equivalent_of_isotopic (isotopic_refl _)⟩

/-- If two framed links are equivalent as oriented framed links, then so are the framed links in
which corresponding components are reversed. -/
theorem exists_equivalent_reorient {K K' : Knot.FramedLink F n} (h : K.Equivalent K')
    (δ : Fin n → Bool) : ∃ ε, (reorient K ε).Equivalent (reorient K' δ) := by
  obtain ⟨σ, hσ⟩ := equivalent_iff_relabel.1 h
  refine ⟨fun i => δ (σ.symm i), equivalent_iff_relabel.2 ⟨σ, ?_⟩⟩
  have e : relabel (reorient K fun i => δ (σ.symm i)) σ = reorient (relabel K σ) δ :=
    eq_of_toFun_eq_of_framing_eq
      (fun i t => show K.toFun (σ i) (Link.flip (δ (σ.symm (σ i))) t) = _ by
        rw [Equiv.symm_apply_apply]; rfl)
      fun i t => show K.framing (σ i) (Link.flip (δ (σ.symm (σ i))) t) = _ by
        rw [Equiv.symm_apply_apply]; rfl
  rw [e]
  exact isotopic_reorient hσ δ

/-- Equivalence of unoriented framed links is an equivalence relation. -/
theorem unorientedEquivalent_equivalence :
    Equivalence (UnorientedEquivalent : Knot.FramedLink F n → Knot.FramedLink F n → Prop) where
  refl K := unorientedEquivalent_of_equivalent (equivalent_of_isotopic (isotopic_refl K))
  symm := by
    rintro K K' ⟨ε, h⟩
    obtain ⟨δ, hδ⟩ := exists_equivalent_reorient (equivalent_symm h) ε
    refine ⟨δ, ?_⟩
    rw [reorient_reorient] at hδ
    simpa [reorient_false] using hδ
  trans := by
    rintro K K' K'' ⟨ε, h⟩ ⟨δ, h'⟩
    obtain ⟨ε', he⟩ := exists_equivalent_reorient h δ
    rw [reorient_reorient] at he
    exact ⟨_, equivalent_trans he h'⟩

/-- Two framed knots are equivalent as unoriented framed knots exactly when the first or its
reverse is isotopic to the second. -/
theorem unorientedEquivalent_iff_of_knot {K K' : Knot.FramedLink F 1} :
    UnorientedEquivalent K K' ↔ K.IsotopicB K' ∨ (reorient K fun _ => true).IsotopicB K' := by
  constructor
  · rintro ⟨ε, h⟩
    rw [equivalent_iff_isotopic_of_knot] at h
    have hε : ε = fun _ => ε 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rw [hε] at h
    cases h0 : ε 0
    · rw [h0, reorient_false] at h
      exact Or.inl h
    · rw [h0] at h
      exact Or.inr h
  · rintro (h | h)
    · exact unorientedEquivalent_of_equivalent (equivalent_of_isotopic h)
    · exact ⟨_, equivalent_of_isotopic h⟩

/-- Without their fields, equivalent unoriented framed links are equivalent unoriented links. -/
theorem unorientedEquivalent_toLink {K K' : Knot.FramedLink F n}
    (h : UnorientedEquivalent K K') : K.toLink.UnorientedEquivalent K'.toLink := by
  obtain ⟨ε, h⟩ := h
  exact (Link.unorientedEquivalent_reorient K.toLink ε).trans
    (Link.Equivalent.unorientedEquivalent (equivalent_toLink h))

end General

section Space

variable {n : ℕ}

/-- The plane circle with the vertical field, run through the other way: the curve turns
clockwise, and the field still points upwards. -/
theorem reorient_verticalUnknot (t : ℝ) :
    (reorient Diagram.verticalUnknot fun _ => true).toFun 0 t =
        !₂[Real.cos t, -Real.sin t, 0] ∧
      (reorient Diagram.verticalUnknot fun _ => true).framing 0 t = Diagram.vertical := by
  refine ⟨?_, rfl⟩
  show unknotCurve (-t) = _
  simp [unknotCurve]

/-- A reversal does not change the self-linking numbers: the Gauss linking integral of a component
with its push-off along the field stays the same. -/
theorem linkingIntegral_pushoff_reorient (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (ε : Fin n → Bool) (i : Fin n) (δ : ℝ) :
    linkingIntegral ((reorient K ε).toFun i)
        (fun t => (reorient K ε).toFun i t + δ • (reorient K ε).framing i t) =
      linkingIntegral (K.toFun i) (fun t => K.toFun i t + δ • K.framing i t) := by
  refine (linkingIntegral_comp_cond (K.toLink.periodic i) (periodic_pushOff K δ i) (ε i)
    (ε i)).trans ?_
  cases ε i <;> simp

/-- Reversing exactly one of two components changes the sign of their linking number. -/
theorem linkingIntegral_reorient_of_ne (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    {ε : Fin n → Bool} {i j : Fin n} (h : ε i ≠ ε j) :
    linkingIntegral ((reorient K ε).toFun i) ((reorient K ε).toFun j) =
      -linkingIntegral (K.toFun i) (K.toFun j) :=
  K.toLink.linkingIntegral_reorient_of_ne h

/-- The Hopf link with the constant field `(0, 1, 1)` on both components. -/
noncomputable def framedHopfLink : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 2 :=
  ⟨hopfLink, fun _ _ => !₂[0, 1, 1], fun _ => contDiff_const, fun _ _ => rfl,
    hopfFramed.not_tangent'⟩

/-- **The framed Hopf link with one component reversed** is the same unoriented framed link as
before, but not the same oriented one: its linking number has the other sign. -/
theorem unorientedEquivalent_not_equivalent_framedHopfLink :
    UnorientedEquivalent (reorient framedHopfLink ![true, false]) framedHopfLink ∧
      ¬ (reorient framedHopfLink ![true, false]).Equivalent framedHopfLink :=
  ⟨unorientedEquivalent_equivalence.symm (unorientedEquivalent_reorient _ _),
    fun h => Knot.not_equivalent_reorient_hopfLink (equivalent_toLink h)⟩

/-- The framed Hopf link is not a trivial unoriented framed link. -/
theorem not_unorientedEquivalent_framedHopfLink_unlinkFramed :
    ¬ UnorientedEquivalent framedHopfLink unlinkFramed :=
  fun h => Knot.not_unorientedEquivalent_hopfLink_unlink (unorientedEquivalent_toLink h)

/-- The self-linking number is an invariant of unoriented framed knots: equivalent ones have, for
all small `ε > 0`, the same Gauss linking integral with their push-offs by `ε`. -/
theorem exists_pos_linkingIntegral_pushoff_eq_of_unorientedEquivalent
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (h : UnorientedEquivalent K K') :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      linkingIntegral (K.toFun 0) (K.pushoff 0 ε) =
        linkingIntegral (K'.toFun 0) (K'.pushoff 0 ε) := by
  rcases unorientedEquivalent_iff_of_knot.1 h with h | h
  · obtain ⟨ε₀, hε₀, hε⟩ := exists_pos_linkingIntegral_pushOff_eq h
    exact ⟨ε₀, hε₀, fun ε h1 h2 => hε ε h1 h2 0⟩
  · obtain ⟨ε₀, hε₀, hε⟩ := exists_pos_linkingIntegral_pushOff_eq h
    exact ⟨ε₀, hε₀, fun ε h1 h2 =>
      (linkingIntegral_pushoff_reorient K _ 0 ε).symm.trans (hε ε h1 h2 0)⟩

/-- **The framing matters without orientations too.**  The plane circle with the vertical field and
the plane circle with this field turned once more around it are different unoriented framed knots,
although their knots are equal. -/
theorem not_unorientedEquivalent_verticalUnknot_twist :
    ¬ UnorientedEquivalent Diagram.verticalUnknot (Diagram.verticalUnknot.twist fun _ => 1) := by
  intro h
  obtain ⟨ε₀, hε₀, hε⟩ := exists_pos_linkingIntegral_pushoff_eq_of_unorientedEquivalent h
  obtain ⟨ε₁, hε₁, hε'⟩ :=
    Diagram.verticalUnknot.exists_pos_forall_linkingIntegral_pushoff_twist fun _ => 1
  have h1 := hε (min ε₀ ε₁) (lt_min hε₀ hε₁) (min_le_left _ _)
  have h2 := hε' (min ε₀ ε₁) (lt_min hε₀ hε₁) (min_le_right _ _) 0
  have h3 : (Diagram.verticalUnknot.twist fun _ => 1).toFun = Diagram.verticalUnknot.toFun :=
    congrArg Link.toFun (Diagram.verticalUnknot.twist_toLink fun _ => 1)
  rw [h3, h2] at h1
  have := Real.pi_pos
  simp at h1

/-- **Unoriented framed links are unions of annuli.**  Two framed links in `ℝ³` are equivalent as
unoriented framed links exactly when they sweep out isotopic unions of embedded annuli. -/
theorem unorientedEquivalent_iff_skeinClass_eq
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} :
    UnorientedEquivalent K K' ↔ K.skeinClass = K'.skeinClass := by
  have key : ∀ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool),
      SharedLemmasB.FramedLinks.reorient (K.reindex σ) ε =
        relabel (reorient K fun i => ε (σ.symm i)) σ := fun σ ε =>
    eq_of_toFun_eq_of_framing_eq
      (fun i t => show _ = K.toFun (σ i) (Link.flip (ε (σ.symm (σ i))) t) by
        rw [Equiv.symm_apply_apply]; rfl)
      fun i t => show _ = K.framing (σ i) (Link.flip (ε (σ.symm (σ i))) t) by
        rw [Equiv.symm_apply_apply]; rfl
  rw [SharedLemmasB.FramedLinks.skeinClass_eq_iff]
  constructor
  · rintro ⟨ε, h⟩
    obtain ⟨σ, hσ⟩ := equivalent_iff_relabel.1 h
    refine ⟨σ, fun i => ε (σ i), ?_⟩
    rw [key]
    simpa using hσ
  · rintro ⟨σ, ε, h⟩
    rw [key] at h
    exact ⟨_, equivalent_iff_relabel.2 ⟨σ, h⟩⟩

end Space

end Published3.FramedLink.Sanity
