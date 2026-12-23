import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Domain
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ConnectedFiniteness
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Model
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsDomain
import Canon.Other.Proofs.TQFT.BordismReversal

/-!
# Connected bordisms from the sphere

Every non-empty surface bounds, together with a sphere, a connected bordism: for a connected
surface the complement of standard handlebodies without a small ball about infinity, for a
disjoint union the reversed pants followed by such bordisms of the parts. Glued to the neck they
give connected fillings of disjoint unions.

## Main results

* `Canon.Neck.exists_bordism_sphere`
* `Canon.Neck.connectedSpace_comp_sum`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.Neck

open Canon.Manifold
open SphereCurves (sphere₂)

/-- The standard handlebodies in space are bounded. -/
theorem exists_norm_le_standardHandlebodyUnion (genera : List ℕ) :
    ∃ R, ∀ p ∈ standardHandlebodyUnion genera, ‖p‖ ≤ R := by
  obtain ⟨g, hg⟩ : ∃ g, ∀ k : Fin genera.length, genera.get k ≤ g :=
    ⟨genera.sum, fun k => List.le_sum_of_mem (List.get_mem genera k)⟩
  refine ⟨2 * (3 * g + 2) + (2 * genera.length + 1), fun p hp => ?_⟩
  obtain ⟨k, hk, -, h2⟩ := mem_standardHandlebodyUnion.1 hp
  have hkg : (genera.get k : ℝ) ≤ g := by exact_mod_cast hg k
  have hkn : (k : ℝ) ≤ genera.length := by exact_mod_cast k.isLt.le
  have h0 : |p 0| ≤ ‖planeCoord p‖ := by
    simpa [planeCoord] using Complex.abs_re_le_norm (planeCoord p)
  have h1 : |p 1| ≤ ‖planeCoord p‖ := by
    simpa [planeCoord] using Complex.abs_im_le_norm (planeCoord p)
  have h2' : |p 2| ≤ 2 * genera.length + 1 :=
    abs_le.2 ⟨by linarith [h2.1, (k : ℕ).cast_nonneg (α := ℝ)], by linarith [h2.2]⟩
  refine le_trans ?_ (show |p 0| + |p 1| + |p 2| ≤ _ by linarith)
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_three, Real.norm_eq_abs]
  nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2)]

/-- A connected surface bounds, with a sphere, a connected bordism. -/
theorem exists_bordism_sphere_of_connected (S : ClosedOrientedManifold 2)
    [ConnectedSpace S.carrier] : ∃ X : Bordism sphere₂ S, ConnectedSpace X.carrier := by
  obtain ⟨genera, c, p₀, hc, hp₀⟩ := StandardPair.exists_collar S
  set D := StandardPair.reverseDomain (p₀ := p₀) hc
  have h0 := StandardPair.zero_mem_carrier hc hp₀
  have h0' := StandardPair.zero_notMem_range hc hp₀
  obtain ⟨R, hR⟩ := exists_norm_le_standardHandlebodyUnion genera
  have hb : ∀ p, ‖D.collarMap p‖ ≤ R + ‖(p₀ : EuclideanSpace ℝ (Fin 3))‖ := fun p =>
    (norm_sub_le _ _).trans (by
      gcongr
      exact hR _ (c (p.1, StandardPair.height p.2)).2)
  have hin : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (D.outside h0 h0').inside :=
    ⟨.inl rfl, fun ⟨p, _, hp⟩ => Tie.inversion_ne_zero (fun h => h0' ⟨_, h⟩) hp⟩
  have hout : (0 : EuclideanSpace ℝ (Fin 3)) ∉ closure (range (D.outside h0 h0').collarMap) := by
    obtain ⟨x⟩ : Nonempty S.carrier := inferInstance
    have hne : ∀ p, D.collarMap p ≠ 0 := fun p h => h0' ⟨p, h⟩
    have hpos : 0 < R + ‖(p₀ : EuclideanSpace ℝ (Fin 3))‖ :=
      (norm_pos_iff.2 (hne (x, 0))).trans_le (hb (x, 0))
    intro h
    have hs : range (D.outside h0 h0').collarMap ⊆
        {v | (R + ‖(p₀ : EuclideanSpace ℝ (Fin 3))‖)⁻¹ ≤ ‖v‖} := by
      rintro _ ⟨p, rfl⟩
      show _ ≤ ‖Tie.inversion (D.collarMap (p.1, -p.2))‖
      rw [Tie.norm_inversion]
      exact inv_anti₀ (norm_pos_iff.2 (hne _)) (hb _)
    have := closure_minimal hs (isClosed_le continuous_const continuous_norm) h
    simp only [mem_ofPred_eq, norm_zero] at this
    exact this.not_gt (inv_pos.2 hpos)
  obtain ⟨ρ, hρ⟩ := (D.outside h0 h0').exists_isPunctureRadius hin hout
  have : ConnectedSpace (D.outside h0 h0').Space := StandardPair.connectedSpace_complement hc hp₀
  exact ⟨_, CollaredDomain.connectedSpace_punctured hρ
    (D.isOrientationReversing_outside_collarMap (StandardPair.isOrientationPreserving_collarMap hc)
      h0 h0')⟩

/-- A connected bordism followed by two connected ones along two non-empty surfaces is
connected. -/
theorem connectedSpace_comp_sum {d : ℕ} {X Y Y' Z Z' : ClosedOrientedManifold d}
    (W : Bordism X (Y.disjointUnion Y')) (U : Bordism Y Z) (U' : Bordism Y' Z')
    [Nonempty Y.carrier] [Nonempty Y'.carrier] [ConnectedSpace W.carrier]
    [ConnectedSpace U.carrier] [ConnectedSpace U'.carrier] :
    ConnectedSpace (W.comp (U.sum U')).carrier := by
  show ConnectedSpace (W.gluing (U.sum U')).Space
  set G := W.gluing (U.sum U')
  obtain ⟨y⟩ := ‹Nonempty Y.carrier›
  obtain ⟨y'⟩ := ‹Nonempty Y'.carrier›
  have hl : IsConnected (range G.inl) := isConnected_range G.continuous_inl
  have hr : IsConnected (range fun u => G.inr (Sum.inl u)) :=
    isConnected_range (G.continuous_inr.comp continuous_inl)
  have hr' : IsConnected (range fun u => G.inr (Sum.inr u)) :=
    isConnected_range (G.continuous_inr.comp continuous_inr)
  have m₁ : (range G.inl ∩ range fun u => G.inr (Sum.inl u)).Nonempty :=
    ⟨_, ⟨W.outCollar (Sum.inl y, 0), rfl⟩, U.inCollar (y, 0),
      (G.inl_eq_inr_iff.2 ⟨Sum.inl y, rfl, rfl⟩).symm⟩
  have m₂ : (range G.inl ∩ range fun u => G.inr (Sum.inr u)).Nonempty :=
    ⟨_, ⟨W.outCollar (Sum.inr y', 0), rfl⟩, U'.inCollar (y', 0),
      (G.inl_eq_inr_iff.2 ⟨Sum.inr y', rfl, rfl⟩).symm⟩
  rw [connectedSpace_iff_univ,
    show (univ : Set G.Space) = (range G.inl ∪ range fun u => G.inr (Sum.inl u)) ∪
      range fun u => G.inr (Sum.inr u) from (eq_univ_of_forall fun q => by
        rcases G.exists_inl_or_inr q with ⟨a, rfl⟩ | ⟨a | a, rfl⟩
        exacts [.inl (.inl ⟨a, rfl⟩), .inl (.inr ⟨a, rfl⟩), .inr ⟨a, rfl⟩]).symm]
  exact (hl.union m₁ hr).union (m₂.mono (inter_subset_inter_left _ subset_union_left)) hr'

/-- The pants read from one sphere to two are connected. -/
theorem connectedSpace_pants : ConnectedSpace RoundPants.bordism.reverse.carrier := by
  have hc : IsConnected (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4) :=
    (convex_closedBall _ _).isConnected (nonempty_closedBall.2 (by norm_num))
  have hl : Metric.sphere RoundPants.leftCentre 1 ⊆ closedBall 0 4 := fun v hv => by
    rw [mem_closedBall_zero_iff]
    have := norm_le_insert' v RoundPants.leftCentre
    rw [mem_sphere_iff_norm.1 hv, RoundPants.norm_leftCentre] at this
    linarith
  have hr : Metric.sphere RoundPants.rightCentre 1 ⊆
      closedBall 0 4 \ ball RoundPants.leftCentre 1 := fun v hv => by
    have h1 := norm_le_insert' v RoundPants.rightCentre
    rw [mem_sphere_iff_norm.1 hv, RoundPants.norm_rightCentre] at h1
    refine ⟨mem_closedBall_zero_iff.2 (by linarith), fun hb => ?_⟩
    have h2 := norm_sub_le_norm_sub_add_norm_sub RoundPants.leftCentre v RoundPants.rightCentre
    rw [mem_sphere_iff_norm.1 hv] at h2
    have := RoundPants.four_le_dist_centres
    rw [mem_ball_iff_norm] at hb
    rw [norm_sub_rev RoundPants.leftCentre v] at h2
    linarith
  refine isConnected_iff_connectedSpace.1 (?_ : IsConnected RoundPants.region)
  rw [show RoundPants.region = (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4 \
    ball RoundPants.leftCentre 1) \ ball RoundPants.rightCentre 1 from sdiff_sdiff.symm]
  exact isConnected_sdiff_ball (isConnected_sdiff_ball hc one_pos hl) one_pos hr

/-- The neck is connected. -/
theorem connectedSpace_shell : ConnectedSpace shell.carrier := by
  have h : IsConnected (closedBall (0 : EuclideanSpace ℝ (Fin 3)) outerRadius \ ball 0 1) :=
    isConnected_sdiff_ball ((convex_closedBall _ _).isConnected
      (nonempty_closedBall.2 outerRadius_pos.le)) one_pos
      (Metric.sphere_subset_closedBall.trans
        (closedBall_subset_closedBall (one_lt_middleRadius.trans middleRadius_lt_outerRadius).le))
  refine isConnected_iff_connectedSpace.1 (?_ : IsConnected shellDomain.carrier)
  rwa [show shellDomain.carrier =
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) outerRadius \ ball 0 1 by
      ext v
      simp [shellDomain, and_comm]]

/-- Every non-empty surface bounds, with a sphere, a connected bordism. -/
theorem exists_bordism_sphere (S : ClosedOrientedManifold 2) [hS : Nonempty S.carrier] :
    ∃ X : Bordism sphere₂ S, ConnectedSpace X.carrier := by
  revert hS
  induction S using ClosedOrientedManifold.induction_components with
  | hempty X hX => intro hS; exact isEmptyElim hS.some
  | hunion X Y Z hY ih e he =>
    intro hX
    rcases isEmpty_or_nonempty Z.carrier with hZ | hZ
    · have : ConnectedSpace X.carrier := by
        have hf : Surjective fun y => e (Sum.inl y) := fun x => by
          rcases h : e.symm x with y | z
          · exact ⟨y, by simp [← h]⟩
          · exact isEmptyElim z
        exact hf.connectedSpace (e.continuous.comp continuous_inl)
      exact exists_bordism_sphere_of_connected X
    · obtain ⟨U, hU⟩ := exists_bordism_sphere_of_connected Y
      obtain ⟨U', hU'⟩ := @ih hZ
      have := connectedSpace_pants
      have : Nonempty sphere₂.carrier := ⟨RadialCollar.direction 0⟩
      exact ⟨(RoundPants.bordism.reverse.comp (U.sum U')).postcomp e he,
        connectedSpace_comp_sum RoundPants.bordism.reverse U U'⟩

end Canon.Neck

end
