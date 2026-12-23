import Canon.Other.Proofs.Lemmas.Manifold.CollaredInclusion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SpanningArch.Class
import Canon.Other.Proofs.Manifold.RibbonGraphCover

/-!
# Pieces of the arch inside larger ones

A piece inside a larger one, which has its coupon, covers there exactly the part of the graph of
the larger piece that lies in it.

## Main results

* `Canon.SpanningArch.Piece.strandsAlong_incl`,
  `Canon.SpanningArch.Piece.incl_mem_image`.
-/

noncomputable section

open Set Metric Module Function Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.SpanningArch

open RoundPants (couponPoint)
open CollaredDomain (incl val_incl)

namespace Piece

variable {B B' : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
  [IsManifold (𝓡 2) ∞ B] [Nonempty B] [TopologicalSpace B']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B'] [IsManifold (𝓡 2) ∞ B'] [Nonempty B']
  (P : Piece B) (Q : Piece B') (r : ℕ) [r.AtLeastTwo] (h : P.domain.carrier ⊆ Q.domain.carrier)

/-- What the arch covers at an abscissa, in a piece. -/
def arcData (x : ℝ) : UnrolledWeightModule r × TangentBundle (collarModel 2) Q.domain.Space ×
    Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
  (UnrolledWeightModule.highestWeightModule r 0,
    Q.domain.lift (archPoint x) (planeFraming (archTangent x)),
    (fun a : ℝ ↦ a • (Q.domain.lift (archPoint x) (archTangent x)).2) '' Ioi 0)

theorem differential_incl_band {i : Fin P.numArcs} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    differential (collarModel 2) (collarModel 2) (incl h) (P.band i t).proj (P.band i t).2 =
        (Q.domain.lift (archPoint (P.abscissa i t))
          (planeFraming (archTangent (P.abscissa i t)))).2 ∧
      differential (collarModel 2) (collarModel 2) (incl h) (P.band i t).proj
          (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun s ↦ (P.band i s).proj) (Icc 0 1) t (1 : ℝ)) =
        (P.right i - P.left i) •
          (Q.domain.lift (archPoint (P.abscissa i t)) (archTangent (P.abscissa i t))).2 := by
  have hm := h (P.archPoint_abscissa_mem i ht)
  have e : incl h (P.band i t).proj = Q.domain.retract (archPoint (P.abscissa i t)) :=
    congrArg Q.domain.retract (P.val_band ht)
  have key : ∀ u w, differential (collarModel 2) (𝓡 3) Q.domain.val
      (incl h (P.band i t).proj) u = w →
      differential (collarModel 2) (𝓡 3) Q.domain.val
        (Q.domain.retract (archPoint (P.abscissa i t))) u = w := fun u w hu ↦ e ▸ hu
  constructor <;> refine (Q.domain.bijective_differential_val
    (Q.domain.retract (archPoint (P.abscissa i t)))).1 ?_
  · exact (key _ _ ((CollaredDomain.differential_val_incl h _ _).trans
      (P.differential_val_band ht))).trans (Q.domain.differential_val_lift hm _).symm
  · refine (key _ _ ((CollaredDomain.differential_val_incl h _ _).trans
      (P.differential_val_velocity ht))).trans ?_
    refine Eq.trans ?_ ((differential (collarModel 2) (𝓡 3) Q.domain.val
      (Q.domain.retract (archPoint (P.abscissa i t)))).map_smul _ _).symm
    exact congrArg ((P.right i - P.left i) • ·) (Q.domain.differential_val_lift hm _).symm

theorem strandsAlong_incl :
    (P.graph r).strandsAlong (collarModel 2) (incl h) univ =
      Q.arcData r '' {x | archPoint x ∈ P.domain.carrier} := by
  have hray : ∀ {k : ℝ}, 0 < k → ∀ v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1),
      (fun a : ℝ ↦ a • k • v) '' Ioi 0 = (fun a : ℝ ↦ a • v) '' Ioi 0 := fun {k} hk v ↦ by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨a * k, mul_pos ha hk, mul_smul a k v⟩
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨a / k, div_pos ha hk, ?_⟩
      show (a / k) • k • v = a • v
      rw [smul_smul, div_mul_cancel₀ a hk.ne']
  have key : ∀ (i : Fin P.numArcs) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ((UnrolledWeightModule.highestWeightModule r 0,
        ⟨incl h (P.band i t).proj,
          differential (collarModel 2) (collarModel 2) (incl h) (P.band i t).proj
            (P.band i t).2⟩,
        (fun a : ℝ ↦ a • differential (collarModel 2) (collarModel 2) (incl h)
          (P.band i t).proj (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun s ↦ (P.band i s).proj)
            (Icc 0 1) t (1 : ℝ))) '' Ioi 0) :
        UnrolledWeightModule r × TangentBundle (collarModel 2) Q.domain.Space ×
          Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) =
      Q.arcData r (P.abscissa i t) := fun i t ht ↦ by
    obtain ⟨h1, h2⟩ := P.differential_incl_band Q h ht
    refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext ?_ (heq_of_eq h1)) ?_)
    · exact congrArg Q.domain.retract (P.val_band ht)
    · show (fun a : ℝ ↦ a • (differential (collarModel 2) (collarModel 2) (incl h)
        (P.band i t).proj _ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) '' Ioi 0 = _
      rw [h2]
      exact hray (sub_pos.2 (P.left_lt i)) _
  ext q
  constructor
  · rintro ⟨e, t, ht, -, rfl⟩
    rcases e with e | i
    · exact e.elim0
    exact ⟨P.abscissa i t, P.archPoint_abscissa_mem i ht, (key i t ht).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := (P.mem_iff x).1 hx
    obtain ⟨t, ht, rfl⟩ := P.exists_abscissa_eq i hi
    exact ⟨Sum.inr i, t, ht, mem_univ _, (key i t ht).symm⟩

omit [IsManifold (𝓡 2) ∞ B'] in
theorem couponsAlong_incl :
    (P.graph r).couponsAlong (incl h) =
      range fun _ : Fin P.numCoupons ↦
        (bareLabel r, fun p : (Icc (0 : ℝ × ℝ) 1 : Set (ℝ × ℝ)) ↦ Q.coupon p.1) := by
  refine congrArg range (funext fun c ↦ Prod.ext rfl (funext fun p ↦ ?_))
  exact congrArg Q.domain.retract (P.val_coupon c.pos p.1)

omit [IsManifold (𝓡 2) ∞ B'] in
theorem incl_refl : incl (D' := Q.domain) (Subset.refl Q.domain.carrier) = id :=
  funext Q.domain.retract_val

/-- If the larger piece has the coupon of the smaller one and that one has every point of the
coupon that lies in it, the graph of the larger piece meets the smaller one in its graph. -/
theorem incl_mem_image (hle : P.numCoupons ≤ Q.numCoupons)
    (hP : 0 < Q.numCoupons → ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      couponPoint q ∈ P.domain.carrier → 0 < P.numCoupons) {z : P.domain.Space} :
    incl h z ∈ (Q.graph r).image ↔ z ∈ (P.graph r).image := by
  rw [Q.mem_image r, P.mem_image r, val_incl h z]
  refine or_congr_right ⟨fun ⟨hc, q, hq, e⟩ ↦ ⟨?_, q, hq, e⟩,
    fun ⟨hc, hq⟩ ↦ ⟨hc.trans_le hle, hq⟩⟩
  exact hP hc q hq (e ▸ P.domain.val_mem z)

end Piece

end Canon.SpanningArch

end
