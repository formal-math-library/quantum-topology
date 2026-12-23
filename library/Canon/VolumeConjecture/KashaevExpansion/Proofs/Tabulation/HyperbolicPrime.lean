import Canon.Bridge.Proofs.Hyperbolic.ComplementHomeomorph
import Canon.Bridge.Proofs.Knot.Menasco.FreeConjugacy
import Canon.Bridge.Proofs.Knot.Menasco.LinkMeridians
import Canon.Bridge.Proofs.Knot.Menasco.SumSplit
import Canon.Bridge.Proofs.Knot.Menasco.SummandCentraliser
import Canon.Bridge.Proofs.Knot.Menasco.UnknotOfLongitude
import Canon.Knot.Hyperbolic
import Canon.Knot.PrimeLink
import Canon.Lemmas.Diagram.ConnectSumSplit
import Canon.Lemmas.Diagram.DualState
import Canon.Lemmas.GroupTheory.AmalgamCommute
import Canon.Lemmas.Hyperbolic.CentraliserSquares
import Canon.Lemmas.Knot.FibreGroup
import Canon.Lemmas.Knot.LinkSumCard
import Canon.Lemmas.Knot.SumHomCount
import Canon.Lemmas.Knot.TorusKnotNoFiniteVolume
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Complement

/-!
# A hyperbolic knot is prime

In the group of a complete hyperbolic manifold the centraliser of an element other than the
identity is commutative. In the group of a connected sum of two knotted knots the meridian
commutes with the longitudes of both summands, and these do not commute in the amalgam.

* `VolumeConjecture.Expansion.commute_of_commute`: commutative centralisers.
* `VolumeConjecture.Expansion.not_isHyperbolic_of_central`: no central element but the identity.
* `VolumeConjecture.Expansion.isPrime_of_isHyperbolic`: a hyperbolic knot is prime.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold Real

namespace VolumeConjecture.Expansion

/-- In the group of a complete hyperbolic structure by orientation-preserving isometries two
elements that commute with an element other than the identity commute with each other. -/
theorem commute_of_commute {X : Type*} [TopologicalSpace X] (S : Hyperbolic.CompleteStructure X)
    (hS : S.Γ ≤ Hyperbolic.orientationPreserving) {q : X} {a x y : FundamentalGroup X q}
    (ha : a ≠ 1) (hx : Commute a x) (hy : Commute a y) : Commute x y := by
  obtain ⟨p, rfl⟩ := S.proj_isQuotientCoveringMap.surjective q
  have : IsIsometricSMul S.Γ Hyperbolic.UpperHalfSpace := ⟨fun g => g.1.isometry⟩
  have e : FundamentalGroup X (S.proj p) ≃* (S.Γ)ᵐᵒᵖ :=
    S.proj_isQuotientCoveringMap.fundamentalGroupEquiv ⟨p, rfl⟩
  obtain ⟨A, hA⟩ := hS (e a).unop.2
  obtain ⟨B, hB⟩ := hS (e x).unop.2
  obtain ⟨C, hC⟩ := hS (e y).unop.2
  have h1 : (e a).unop ≠ 1 := fun h =>
    ha (e.injective (MulOpposite.unop_injective (by simpa using h)))
  have hfix : ¬∃ z : Hyperbolic.UpperHalfSpace, A • z = z := by
    rintro ⟨z, hz⟩
    exact h1 (Subtype.ext (S.free _ (e a).unop.2 z (by rw [← hA]; exact hz)))
  have hAB : ∀ {g : FundamentalGroup X (S.proj p)}, Commute a g →
      ((e a).unop : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) * (e g).unop =
        (e g).unop * (e a).unop := fun {g} h => by
    rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, ← MulOpposite.unop_mul, ← MulOpposite.unop_mul,
      ← map_mul, ← map_mul, h.eq]
  have key := Hyperbolic.moebius_comm_of_commute hfix
    (fun h => h1 (Subtype.ext (hA ▸ h))) (hA.symm ▸ hB.symm ▸ hAB hx)
    (hA.symm ▸ hC.symm ▸ hAB hy)
  rw [hB, hC, ← Subgroup.coe_mul, ← Subgroup.coe_mul, ← MulOpposite.unop_mul,
    ← MulOpposite.unop_mul, ← map_mul, ← map_mul] at key
  exact (e.injective (MulOpposite.unop_injective (Subtype.ext key))).symm

/-- A link of the sphere is not hyperbolic when its group has a central element other than the
identity at every base point. -/
theorem not_isHyperbolic_of_central
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : ∀ x : L.complement, ∃ z : FundamentalGroup L.complement x, z ≠ 1 ∧ ∀ g, Commute g z) :
    ¬L.IsHyperbolic := fun ⟨S, _, hv⟩ => by
  obtain ⟨z, hz, hc⟩ := h (S.proj (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos))
  obtain ⟨w, hw, hw1, hwc⟩ := S.exists_mem_ne_one_forall_mul_comm
    (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos) hz hc
  exact hv.ne (S.volume_eq_top_of_central w hw hw1 hwc)

/-- Knots equivalent without orientation have homeomorphic complements. -/
theorem nonempty_homeomorph_of_unorientedEquivalent
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : L.UnorientedEquivalent L') : Nonempty (↥L.complement ≃ₜ ↥L'.complement) := by
  obtain ⟨σ, ε, hiso⟩ := h
  obtain ⟨e⟩ := hiso.nonempty_homeomorph_complement
  refine ⟨(Homeomorph.setCongr ?_).trans e⟩
  ext z
  simp [Knot.Link.complement, Knot.Link.carrier_reindex,
    Knot.Link.carrier_reorient]

/-- The group of a knot of space and of its image in the sphere are the same, also as to
centralisers. -/
theorem commute_of_commute_toSphere {l : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : l.toSphere.IsHyperbolic) {q : l.complement} {a x y : FundamentalGroup l.complement q}
    (ha : a ≠ 1) (hx : Commute a x) (hy : Commute a y) : Commute x y := by
  obtain ⟨S, hS, -⟩ := h
  let z := S.proj (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)
  let c : ↥l.complement ≃ₜ ↥(range (l 0))ᶜ :=
    Homeomorph.setCongr (Knot.Tube.coe_complement_knot l)
  obtain ⟨f⟩ := Knot.nonempty_mulEquiv_fundamentalGroup_complement_toSphere l (c q) z
  let g := (MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective c q)).trans f.symm
  exact Commute.of_map g.injective (commute_of_commute S hS
    (fun h => ha (g.injective (h.trans g.map_one.symm))) (hx.map g.toMonoidHom)
    (hy.map g.toMonoidHom))

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {P : Diagram.PD} {o : P.Orientation}

open Canon in
/-- A knot is trivial, or some element commutes with a meridian and is no power of it. -/
theorem exists_commute_notMem_zpowers (hD : P.IsDiagramOf o L) {u : L.complement}
    (E : FundamentalGroup L.complement u ≃* (P.toLinkDiagram o).WirtingerGroup)
    (m : FundamentalGroup L.complement u)
    (hgen : (∃ x, IsConj (E m) ((P.toLinkDiagram o).arcGen x)) ∨
      ∃ k, IsConj (E m) ((P.toLinkDiagram o).circleGen k))
    {ν : FundamentalGroup L.complement u} (hν : IsConj m ν ∨ IsConj m⁻¹ ν) :
    (∃ a, Commute a ν ∧ a ∉ Subgroup.zpowers ν) ∨
      L.UnorientedEquivalent (Knot.trivialLink 1) := by
  classical
  by_cases hx : P.numCrossings = 0
  · exact .inr (hD.unorientedEquivalent_trivialLink_of_numCrossings_eq_zero hx)
  have hl : P.loops = 0 := (Diagram.PD.IsConnected.loops_eq_zero_and_reflTransGen
    (Diagram.PD.isConnected_of_numComponents_eq_one _ hD.numComponents_eq)
    ⟨0, Nat.pos_of_ne_zero hx⟩).1
  obtain ⟨x, hx'⟩ : ∃ x, IsConj (E m) ((P.toLinkDiagram o).arcGen x) :=
    hgen.resolve_right fun ⟨k, _⟩ => by
      have : k.1 < P.loops := k.2
      omega
  obtain ⟨v, hv⟩ := ((P.toLinkDiagram o).isWirtingerLabelling_arcGen).exists_eq_outSlot x
  rw [hv] at hx'
  set x₀ := (P.toLinkDiagram o).arcGen (v.1, (P.toLinkDiagram o).outSlot v.1 v.2)
  set U := (P.toLinkDiagram o).upperProduct (P.toLinkDiagram o).arcGen v
    (minimalPeriod (P.toLinkDiagram o).nextVisit v)
  by_cases hU : U ∈ Subgroup.zpowers x₀
  · exact .inr (hD.unorientedEquivalent_trivialLink_of_upperProduct_mem_zpowers v hU)
  have hcomm : Commute U x₀ :=
    ((P.toLinkDiagram o).isWirtingerLabelling_arcGen).commute_upperProduct v
  obtain ⟨ε, c, hε, hc⟩ : ∃ (ε : ℤ) (c : (P.toLinkDiagram o).WirtingerGroup),
      (ε = 1 ∨ ε = -1) ∧ E ν = MulAut.conj c (x₀ ^ ε) := by
    rcases hν with h | h <;> have h' := E.toMonoidHom.map_isConj h
    · obtain ⟨c, hc⟩ := isConj_iff.1 (hx'.symm.trans h')
      exact ⟨1, c, .inl rfl, by simpa using hc.symm⟩
    · rw [map_inv] at h'
      have hx'' := hx'.symm.zpow_right (-1)
      rw [zpow_neg_one, zpow_neg_one] at hx''
      obtain ⟨c, hc⟩ := isConj_iff.1 (hx''.trans h')
      exact ⟨-1, c, .inr rfl, by simpa using hc.symm⟩
  refine .inl ⟨E.symm (MulAut.conj c U), Commute.of_map E.injective ?_, fun ⟨k, hk⟩ => hU ?_⟩
  · rw [E.apply_symm_apply, hc]
    exact (hcomm.zpow_right ε).map (MulAut.conj c).toMonoidHom
  · refine ⟨ε * k, (MulAut.conj c).injective ?_⟩
    show MulAut.conj c (x₀ ^ (ε * k)) = _
    rw [zpow_mul, map_zpow, ← hc, ← map_zpow]
    exact (congrArg E hk).trans (E.apply_symm_apply _)

open Canon Knot in
/-- In a connected sum of two knots whose group has commutative centralisers one summand is
trivial. -/
theorem trivial_summand_of_commute {n₁ n₂ : ℕ}
    {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}
    (h : L₁.IsConnectedSum L₂ L)
    (hcom : ∀ l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, l.IsotopicB L →
      ∀ (q : l.complement) (a x y : FundamentalGroup l.complement q),
        a ≠ 1 → Commute a x → Commute a y → Commute x y) :
    (n₁ = 1 ∧ L₁.UnorientedEquivalent (trivialLink n₁)) ∨
      (n₂ = 1 ∧ L₂.UnorientedEquivalent (trivialLink n₂)) := by
  have hcard := h.card_eq
  obtain ⟨l₁, l₂, l, i₁, i₂, i, hiso₁, hiso₂, hiso, hpos, hl, hr, hall⟩ := h
  obtain rfl : n₁ = 1 := by have := i₁.isLt; have := i₂.isLt; omega
  obtain rfl : n₂ = 1 := by omega
  obtain rfl := Subsingleton.elim i₁ 0
  obtain rfl := Subsingleton.elim i₂ 0
  obtain rfl := Subsingleton.elim i 0
  obtain ⟨P₁, o₁, hP₁⟩ := l₁.exists_code
  obtain ⟨P₂, o₂, hP₂⟩ := l₂.exists_code
  obtain ⟨u₁, E₁, m₁, g₁, -, -, k₁, -⟩ := hP₁.exists_meridianClasses
  obtain ⟨u₂, E₂, m₂, g₂, -, -, k₂, -⟩ := hP₂.exists_meridianClasses
  have hpos' := hpos
  obtain ⟨⟨c₁, hc₁, hcap₁, -⟩, ⟨c₂, hc₂, hcap₂, -⟩, -, -⟩ := hpos
  have hcos : Real.cos (-(π / 2)) = 0 := by simp
  have hq₁ : (!₂[0, -1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ range (l₁ 0) :=
    ⟨-(π / 2), by rw [hcap₁ _ (by rw [hcos]; exact hc₁)]; simp⟩
  have hq₂ : (!₂[0, -1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ range (l₂ 0) :=
    ⟨-(π / 2), by rw [hcap₂ _ (by rw [hcos]; exact hc₂)]; simp⟩
  obtain ⟨N₁, hN₁, hk₁⟩ := k₁ 0 _ hq₁
  obtain ⟨N₂, hN₂, hk₂⟩ := k₂ 0 _ hq₂
  obtain ⟨y₁, y₂, y, j₁, j₂, ν₁, ν₂, hν, hex, -, -, ⟨γ₁, hγ₁, hγν₁⟩, ⟨γ₂, hγ₂, hγν₂⟩, -,
      ⟨χ₁, hχ₁⟩, χ₂, hχ₂⟩ :=
    Link.exists_sumSplit l₁ l₂ l hpos' hl hr hall (inter_mem hN₁ hN₂)
  have := l₁.pathConnectedSpace_complement
  have := l₂.pathConnectedSpace_complement
  let t₁ := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath u₁ y₁)
  let t₂ := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath u₂ y₂)
  have hν₁ : IsConj (t₁ (m₁ 0)) ν₁ ∨ IsConj (t₁ (m₁ 0))⁻¹ ν₁ := by
    obtain ⟨k, hk⟩ := hk₁ γ₁ fun z => (hγ₁ z).1
    refine isConj_or_isConj_inv_of_zpow (k := k) ?_ χ₁ hχ₁
    rw [← map_zpow]
    exact (hk.transfer _).isConj hγν₁
  have hν₂ : IsConj (t₂ (m₂ 0)) ν₂ ∨ IsConj (t₂ (m₂ 0))⁻¹ ν₂ := by
    obtain ⟨k, hk⟩ := hk₂ γ₂ fun z => (hγ₂ z).2
    refine isConj_or_isConj_inv_of_zpow (k := k) ?_ χ₂ hχ₂
    rw [← map_zpow]
    exact (hk.transfer _).isConj hγν₂
  rcases exists_commute_notMem_zpowers hP₁ (t₁.symm.trans E₁) (t₁ (m₁ 0)) (by simpa using g₁ 0)
    hν₁ with ⟨a₁, ha₁, hn₁⟩ | he
  swap
  · exact .inl ⟨rfl, (hiso₁.symm.equivalent.unorientedEquivalent).trans he⟩
  rcases exists_commute_notMem_zpowers hP₂ (t₂.symm.trans E₂) (t₂ (m₂ 0)) (by simpa using g₂ 0)
    hν₂ with ⟨a₂, ha₂, hn₂⟩ | he
  swap
  · exact .inr ⟨rfl, (hiso₂.symm.equivalent.unorientedEquivalent).trans he⟩
  exfalso
  have hord : ∀ {H : Type} [Group H] {ν : H} (χ : H →* Multiplicative ℤ),
      χ ν = Multiplicative.ofAdd 1 → ¬IsOfFinOrder ν := fun {H} _ {ν} χ hχ h => by
    have := χ.isOfFinOrder h
    rw [hχ, isOfFinOrder_iff_pow_eq_one] at this
    obtain ⟨k, hk, hk1⟩ := this
    have := congrArg Multiplicative.toAdd hk1
    simp at this
    omega
  refine Subgroup.not_commute_of_amalgam (hord χ₁ hχ₁) (hord χ₂ hχ₂) hex hn₁ hn₂ ?_
  obtain ⟨χ, hχl, -⟩ := hex _ χ₁ χ₂ (hχ₁.trans hχ₂.symm)
  refine hcom l hiso y (j₁ ν₁) _ _ (fun h1 => ?_) (ha₁.symm.map j₁)
    (hν ▸ ha₂.symm.map j₂)
  have := DFunLike.congr_fun hχl ν₁
  rw [MonoidHom.comp_apply, h1, map_one, hχ₁] at this
  exact Multiplicative.ofAdd.injective.ne (one_ne_zero (α := ℤ))
    (this.symm.trans ofAdd_zero.symm)

/-- **A hyperbolic knot is prime.** -/
theorem isPrime_of_isHyperbolic
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsHyperbolic) : K.IsPrime := by
  refine ⟨fun ⟨_, _, hu⟩ => ?_, fun n₁ n₂ L₁ L₂ l hl hsum => ?_⟩
  · obtain ⟨e⟩ := nonempty_homeomorph_of_unorientedEquivalent (hu.trans
      (Knot.Link.isotopic_toSphere_iff.2
        Knot.trivialLink_one_isotopic_unknot).equivalent.unorientedEquivalent)
    refine not_isHyperbolic_of_central (fun x => ?_) (isHyperbolic_of_homeomorph e hK)
    show ∃ z : FundamentalGroup ↥(Knot.unknot.toSphere.carrierᶜ) x, z ≠ 1 ∧ ∀ g, Commute g z
    let φ := Knot.unknotGroupEquiv x
    refine ⟨φ.symm (Multiplicative.ofAdd 1), fun h1 => ?_, fun g => φ.injective ?_⟩
    · have := (φ.symm.injective (h1.trans φ.symm.map_one.symm))
      exact one_ne_zero (α := ℤ) (Multiplicative.ofAdd.injective this)
    · rw [φ.map_mul, φ.map_mul, mul_comm]
  · refine trivial_summand_of_commute hsum fun l' hiso q a x y ha hx hy => ?_
    obtain ⟨e⟩ := nonempty_homeomorph_of_unorientedEquivalent
      ((Knot.Link.isotopic_toSphere_iff.2 hiso).equivalent.unorientedEquivalent.trans hl)
    exact commute_of_commute_toSphere (isHyperbolic_of_homeomorph e.symm hK) ha hx hy

end VolumeConjecture.Expansion
