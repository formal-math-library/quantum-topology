import Canon.Lemmas.Checks.DihedralThreeCocycle
import Canon.Lemmas.Knot.TorusKnotDiagram
import Canon.Lemmas.Knot.TorusKnotNoFiniteVolume
import Canon.Lemmas.Links3.Proofs.Knot.DoubleTwistKnots
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.Symmetry

/-!
# Double twist knots with a band of one half twist

The double twist knots `J(k, 1)` and `J(k, -1)` are the torus knots on two strands, so they are not
hyperbolic.

## Main results

* `KashaevVolumeConjecture.torusLink_iso_doubleTwistDiagram`: the diagram of `J(m, -1)`.
* `KashaevVolumeConjecture.not_isHyperbolic_of_isDoubleTwist_one`: these knots are not hyperbolic.
-/

open scoped Manifold
open Knot Checks.DoubleTwist Checks.DihedralThreeCocycle
open VolumeConjecture.Expansion
open Published3.Links Published3.Links.DoubleTwist

namespace KashaevVolumeConjecture

/-- The arcs of two bands, the first of a single crossing, run round a necklace. -/
theorem arc_one {m n c : ℕ} (hn : n = m + 1) (hc : c < n) :
    Arc 1 m (c, 0) ((c + 1) % n, 1) ∧ Arc 1 m (c, 3) ((c + 1) % n, 2) := by
  subst hn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl : c = 0 := by omega
    exact ⟨.west one_pos rfl, .east one_pos rfl⟩
  rcases c with _ | j
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨.northWest one_pos hm, .northEast one_pos hm⟩
  rw [add_comm j 1]
  rcases Nat.lt_or_ge (j + 1) m with hj | hj
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨.left hj, .right hj⟩
  · obtain rfl : m = j + 1 := by omega
    rw [show (1 + j + 1) % (j + 1 + 1) = 0 by rw [add_comm 1 j, Nat.mod_self]]
    exact ⟨(Arc.southWest one_pos hm).symm, (Arc.southEast one_pos hm).symm⟩

/-- The diagram of `J(m, -1)` is the closure of the braid `σ₁ ^ (m + 1)` on two strands. -/
theorem torusLink_iso_doubleTwistDiagram (m : ℕ) :
    (torusLink (m + 1) true).Iso (doubleTwistDiagram m (-1)) := by
  rw [doubleTwistDiagram_eq]
  have hl : (torusWord (m + 1) true).length = m + 1 := length_torusWord _ _
  have hn : m + 1 = (Diagram.denominator (bands (decide ((-1 : ℤ) < 0)) (decide (0 < (m : ℤ)))
      (-1 : ℤ).natAbs (m : ℤ).natAbs)).numCrossings :=
    (Nat.add_comm m 1).trans ((numCrossings_vTwist m).trans
      (congrArg (· + m) ((numCrossings_hTwist 1).trans (Nat.zero_add 1)))).symm
  refine ⟨?_, finCongr (hl.trans hn), 0, fun c i => ?_, fun c i => ?_⟩
  · rw [loops_torusLink m.succ_pos]
    exact (loops_bands _ _ (by simp)).symm
  · have key := forall_edge (n := m + 1) (b := true)
      (P := fun d e => Arc 1 m (d.1.val, d.2) (e.1.val, e.2)) (fun _ _ => Arc.symm)
      (fun c => (arc_one hl c.isLt).1) (fun c => (arc_one hl c.isLt).2) (c, i)
    have h := (key.meets (p := decide ((-1 : ℤ) < 0)) (q := decide (0 < (m : ℤ)))).edge_eq
      (x := (finCongr (hl.trans hn) c, i))
    simp only [Pi.zero_apply, add_zero]
    exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · have hc : c.val < m + 1 := c.isLt.trans_eq hl
    have h : (torusLink (m + 1) true).isOver (c, i) = (decide (i = 1 ∨ i = 3) == true) :=
      congrArg (decide (i = 1 ∨ i = 3) == ·) (congrArg Prod.snd (get_torusWord _ _ c))
    rw [h, Pi.zero_apply, add_zero, isOver_bands]
    congr 1
    split_ifs with h1
    · rfl
    · have h1' : ¬ c.val < 1 := h1
      simp
      omega

/-- The complements of knots that differ by an isotopy and a change of direction are
homeomorphic. -/
theorem nonempty_homeomorph_complement {K K' : SphereKnot} (h : K.UnorientedEquivalent K') :
    Nonempty (↥K.complement ≃ₜ ↥K'.complement) := by
  obtain ⟨f, -, -, h1⟩ := h.ambientIsotopic_carrier
  refine ⟨(f 1).subtype fun x => not_congr ?_⟩
  rw [← h1]
  exact (f 1).injective.mem_set_image.symm

/-- A knot that is `J(m, -1)` for a natural number `m` is a torus knot, so it is not hyperbolic. -/
theorem not_isHyperbolic_of_isDoubleTwist_natCast {m : ℕ} {K : SphereKnot}
    (h : IsDoubleTwist m (-1) K) : ¬ K.IsHyperbolic := by
  obtain ⟨o, L, hL, D, hD, hDL⟩ := h
  obtain ⟨o', ho'⟩ := hD.of_iso (torusLink_iso_doubleTwistDiagram m).symm
  have hK : (torusLink (m + 1) true).IsDiagramOfSphere o' K := ⟨L, hL, D, ho', hDL⟩
  have hw : (List.replicate (m + 1) ((List.finRange (2 - 1)).map fun i => (i, true))).flatten =
      torusWord (m + 1) true := by
    generalize m + 1 = n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih]; rfl
  have hmk : Braid.BraidGroup.mk 2 (FreeGroup.mk (torusWord (m + 1) true)) =
      Braid.torusBraid 2 ((m + 1 : ℕ) : ℤ) := by
    rw [← hw, Braid.ClosedBraid.mk_flatten_replicate, Braid.mk_map_true_eq_prod,
      Braid.torusBraid_natCast]
  have hg : Int.gcd ((m + 1 : ℕ) : ℤ) ((2 : ℕ) : ℤ) = 1 := by
    have hc := (Braid.numComponents_closureDiagram (torusWord (m + 1) true)).symm.trans
      hK.numComponents_eq
    rwa [hmk, Diagram.numCycles_eq_natCard,
      Braid.card_quotient_sameCycle_toPerm_torusBraid two_pos, Int.gcd_comm] at hc
  have hT := isDiagramOfSphere_closureDiagram_torusKnot m.succ_pos le_rfl hg
  rw [hw] at hT
  intro hhyp
  obtain ⟨S, -, hS⟩ := isHyperbolic_of_homeomorph (nonempty_homeomorph_complement
    (CommonDiagram.unorientedEquivalent ⟨_, hK⟩ ⟨_, hT⟩)).some hhyp
  exact hS.ne (volume_eq_top_of_completeStructure_complement_torusKnot _ _ hg S)

/-- **Double twist links with the same fraction.**  If `1 - k l` and `1 - k' l'` agree up to the
sign `σ`, and `l` and `σ l'` are congruent modulo this number, then `J(k, l)` is `J(k', l')`. -/
theorem isDoubleTwist_of_modEq {k l k' l' : ℤ} (σ : ℤˣ) (h0 : 1 - k * l ≠ 0) (hl : l ≠ 0)
    (hl' : l' ≠ 0) (h : 1 - k' * l' = σ * (1 - k * l)) (hc : σ * l' ≡ l [ZMOD 1 - k * l]) {n : ℕ}
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hK : IsDoubleTwist k l K) : IsDoubleTwist k' l' K := by
  obtain ⟨m, K₁, o, h₁⟩ := CommonDiagram.exists_link
    (Diagram.numerator (Diagram.rationalTangle [-k, l]))
  obtain ⟨m', K₂, o', h₂⟩ := CommonDiagram.exists_link
    (Diagram.numerator (Diagram.rationalTangle [-k', l']))
  obtain ⟨g, hg, hgi⟩ := TwoBridgeCover.exists_isotopicB_refl_image_carrier
    (p := 1 - k * l) (q := l) (q' := σ * l') (σ := 1) (σ' := σ) h0 hl (mul_ne_zero σ.ne_zero hl')
    (by simp [Diagram.fraction]; ring)
    (by rw [← h, ← mul_assoc, ← Units.val_mul, Int.units_mul_self]; simp [Diagram.fraction]; ring)
    (Or.inl hc) h₁ h₂
  obtain ⟨f, hf, hf0, hf1⟩ := Canon.exists_family_of_isotopicB hg.symm
  have h12 : OrientationPreservingEquivalent K₁.carrier K₂.carrier :=
    Checks.LinkEquivalence.orientationPreservingEquivalent_iff_ambientIsotopic.2
      ⟨f, hf, Homeomorph.ext hf0, (congrArg (· '' K₁.carrier) (funext hf1)).trans hgi⟩
  obtain rfl := Link.eq_of_orientationPreservingEquivalent K₁ K₂ h12
  have hK₁ := isDoubleTwist_of_numerator h₁
  obtain rfl : m = n := hK₁.choose_spec.numComponents_eq.symm.trans
    hK.choose_spec.numComponents_eq
  exact CommonDiagram.exists_isDiagramOfSphere (isDoubleTwist_of_numerator h₂)
    ((K₁.unorientedEquivalent_of_orientationPreservingEquivalent K₂ h12).symm.trans
      (CommonDiagram.unorientedEquivalent hK₁ hK))

/-- The knots `J(k, 1)` and `J(k, -1)` are not hyperbolic. -/
theorem not_isHyperbolic_of_isDoubleTwist_one {k l : ℤ} (hl : l = 1 ∨ l = -1) {K : SphereKnot}
    (h : IsDoubleTwist k l K) : ¬ K.IsHyperbolic := by
  have hneg : ∀ {k : ℤ} {K : SphereKnot}, 0 ≤ k → IsDoubleTwist k (-1) K → ¬ K.IsHyperbolic := by
    intro k K hk h
    lift k to ℕ using hk
    exact not_isHyperbolic_of_isDoubleTwist_natCast h
  have hpos : ∀ {k : ℤ} {K : SphereKnot}, 0 < k → IsDoubleTwist k 1 K → ¬ K.IsHyperbolic := by
    intro k K hk h
    have hk1 : k ≠ 1 := by
      rintro rfl
      have := h.choose_spec.numComponents_eq
      revert this
      decide
    exact hneg (by omega : 0 ≤ k - 2) (isDoubleTwist_of_modEq (-1) (by omega) one_ne_zero (by simp)
      (by simp; ring) (by simp) h)
  rcases hl with rfl | rfl
  · rcases lt_or_ge 0 k with hk | hk
    · exact hpos hk h
    · intro hK
      exact hneg (neg_nonneg.2 hk) (isDoubleTwist_sphereMirror_iff.2
        (by rwa [neg_neg, neg_neg])) (isHyperbolic_sphereMirror hK)
  · rcases lt_or_ge k 0 with hk | hk
    · intro hK
      exact hpos (neg_pos.2 hk) (isDoubleTwist_sphereMirror_iff.2
        (by rwa [neg_neg])) (isHyperbolic_sphereMirror hK)
    · exact hneg hk h

end KashaevVolumeConjecture
