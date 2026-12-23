import Canon.Bridge.Proofs.Knot.Menasco.SummandCentraliser
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DiagramOctahedra.CornerSum

/-!
# The corners of the octahedra along a knot

Along the knot the coordinate of the point below the diagram changes at the overcrossings only,
there by the sum over the corners of the octahedron.  After one turn round the knot it has changed
by the longitude.  So the sum over all corners is a unit.

## Main results

* `KashaevVolumeConjecture.DiagramOctahedra.sum_cornerSum_eq`
-/

noncomputable section

open Diagram Knot Function

namespace KashaevVolumeConjecture.DiagramOctahedra

open CornerCount

variable {P : PD} (o : P.Orientation)

/-- The dart at which a visit of a crossing begins. -/
def inDart (v : P.Crossing × Bool) : P.Dart :=
  P.slotDart o (v.1, (P.toLinkDiagram o).inSlot v.1 v.2)

/-- The dart at which a visit of a crossing ends. -/
def outDart (v : P.Crossing × Bool) : P.Dart :=
  P.slotDart o (v.1, (P.toLinkDiagram o).outSlot v.1 v.2)

theorem opp_inDart (v : P.Crossing × Bool) : P.opp (inDart o v) = outDart o v := by
  obtain ⟨c, b⟩ := v
  have h : ∀ s : Fin 4, P.opp (P.slotDart o (c, s)) = P.slotDart o (c, s + 2) := fun s => by
    rw [← P.rot_rot, PD.rot_slotDart, PD.rot_slotDart, add_assoc]
    rfl
  refine (h _).trans (congrArg (fun s => P.slotDart o (c, s)) ?_)
  cases b <;> cases hp : P.isPositiveAt o c <;>
    simp [Canon.LinkDiagram.inSlot, Canon.LinkDiagram.outSlot, hp]

theorem isOver_inDart (v : P.Crossing × Bool) : P.isOver (inDart o v) = v.2 := by
  obtain ⟨c, b⟩ := v
  refine (P.isOver_slotDart o _).trans ?_
  cases b <;> cases hp : P.isPositiveAt o c <;> simp [Canon.LinkDiagram.inSlot, hp]

/-- The edge that leaves a visit enters the next visit. -/
theorem slot_nextVisit (D : Canon.LinkDiagram) (v : Fin D.numCrossings × Bool) :
    ((D.nextVisit v).1, D.inSlot (D.nextVisit v).1 (D.nextVisit v).2) =
      D.edge (v.1, D.outSlot v.1 v.2) :=
  D.inSlot_visitOfSlot (by rw [D.isOutgoing_edge, D.isOutgoing_outSlot]; rfl)

theorem inDart_nextVisit (v : P.Crossing × Bool) :
    inDart o ((P.toLinkDiagram o).nextVisit v) = P.edge (outDart o v) :=
  (congrArg (P.slotDart o) (slot_nextVisit (P.toLinkDiagram o) v)).trans
    (PD.slotDart_toLinkDiagram_edge P o _)

variable {d₀ : P.Dart} {G : Type*} [Group G] {φ : DehnGroup P d₀ →* G}
  {g : Fin P.numCrossings × Fin 4 → G}
  (hg : ∀ x, g x = if o.out (P.slotDart o x) then (φ (DehnGroup.meridian P d₀ (P.slotDart o x)))⁻¹
    else φ (DehnGroup.meridian P d₀ (P.slotDart o x)))

include hg

theorem meridian_outDart (v : P.Crossing × Bool) :
    φ (DehnGroup.meridian P d₀ (outDart o v)) =
      (g (v.1, (P.toLinkDiagram o).outSlot v.1 v.2))⁻¹ := by
  rw [hg, if_pos, inv_inv]
  · rfl
  · rw [PD.out_slotDart]
    obtain ⟨c, b⟩ := v
    cases b <;> cases hp : P.isPositiveAt o c <;> simp [Canon.LinkDiagram.outSlot, hp]

/-- The meridian of the strand above an undercrossing. -/
theorem meridian_rot_inDart {v : P.Crossing × Bool} (hv : v.2 = false) :
    (φ (DehnGroup.meridian P d₀ (P.rot (inDart o v))))⁻¹ =
      g (v.1, 1) ^ (P.toLinkDiagram o).longitudeExponent v := by
  obtain ⟨c, b⟩ := v
  obtain rfl : b = false := hv
  have h : P.rot (inDart o (c, false)) = P.slotDart o (c, 1) := PD.rot_slotDart _ _
  have h' : (P.toLinkDiagram o).longitudeExponent (c, false) =
    if P.isPositiveAt o c then 1 else -1 := rfl
  refine Eq.trans ?_ (congrArg (g (c, 1) ^ ·) h'.symm)
  rw [h, hg, PD.out_slotDart]
  cases hp : P.isPositiveAt o c <;> simp

omit hg

/-- A sum over a set that one cycle of a permutation fills, in the order of the cycle. -/
theorem sum_iterate {A M : Type*} [Fintype A] [AddCommMonoid M] (σ : Equiv.Perm A) {v : A}
    (h : ∀ w, ∃ k, σ^[k] v = w) (F : A → M) :
    ∑ j ∈ Finset.range (minimalPeriod σ v), F (σ^[j + 1] v) = ∑ x, F x := by
  have hN : 0 < minimalPeriod σ v :=
    minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts v)
  refine Finset.sum_nbij (fun j => σ^[j + 1] v) (fun _ _ => Finset.mem_univ _)
    (fun i hi j hj e => ?_) (fun x _ => ?_) fun _ _ => rfl
  · simp only [iterate_succ_apply'] at e
    exact iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) (σ.injective e)
  · obtain ⟨k, hk⟩ := h (σ.symm x)
    refine ⟨k % minimalPeriod σ v, by simpa using Nat.mod_lt k hN, ?_⟩
    simp only [iterate_succ_apply']
    rw [iterate_mod_minimalPeriod_eq, hk, Equiv.apply_symm_apply]

/-- The product of the upper arcs carries the first meridian to the one after `j` visits. -/
theorem outSlot_mul_upperProduct {D : Canon.LinkDiagram} {g : Fin D.numCrossings × Fin 4 → G}
    (hl : D.IsWirtingerLabelling g) (v : Fin D.numCrossings × Bool) (j : ℕ) :
    g ((D.nextVisit^[j] v).1, D.outSlot (D.nextVisit^[j] v).1 (D.nextVisit^[j] v).2) *
        D.upperProduct g v j = D.upperProduct g v j * g (v.1, D.outSlot v.1 v.2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Canon.LinkDiagram.upperProduct_succ, mul_assoc _ (D.upperProduct g v j), ← ih,
      hl.outSlot_eq_conj (D.nextVisit^[j + 1] v), iterate_succ_apply', hl.inSlot_nextVisit]
    group

/-- Every dart is an end of the arc that leaves some visit. -/
theorem exists_eq_outDart (d : P.Dart) : ∃ u, d = outDart o u ∨ d = P.edge (outDart o u) := by
  obtain ⟨x, rfl⟩ := (P.slotDart o).surjective d
  have key : ∀ (D : Canon.LinkDiagram) (x : Fin D.numCrossings × Fin 4),
      ∃ u : Fin D.numCrossings × Bool, x = (u.1, D.outSlot u.1 u.2) ∨
        D.edge x = (u.1, D.outSlot u.1 u.2) := fun D x => by
    cases h : D.isOutgoing x
    · exact ⟨_, .inr (D.outSlot_visitOfSlot (by rw [D.isOutgoing_edge, h]; rfl)).symm⟩
    · exact ⟨_, .inl (D.outSlot_visitOfSlot h).symm⟩
  obtain ⟨u, hu | hu⟩ := key (P.toLinkDiagram o) x
  · exact ⟨u, .inl (congrArg (P.slotDart o) hu)⟩
  · refine ⟨u, .inr ?_⟩
    have h := (PD.slotDart_toLinkDiagram_edge P o x).symm.trans (congrArg (P.slotDart o) hu)
    rw [← P.edge_edge (P.slotDart o x), h]
    rfl

omit hg in
/-- If one meridian of a knot is trivial, all are. -/
theorem map_meridian_eq_one {v : Fin (P.toLinkDiagram o).numCrossings × Bool}
    (hv : ∀ w, ∃ k, (P.toLinkDiagram o).nextVisit^[k] v = w) {d : P.Dart}
    (hd : φ (DehnGroup.meridian P d₀ d) = 1) (d' : P.Dart) :
    φ (DehnGroup.meridian P d₀ d') = 1 := by
  have hedge : ∀ d, φ (DehnGroup.meridian P d₀ (P.edge d)) = 1 ↔
      φ (DehnGroup.meridian P d₀ d) = 1 := fun d => by
    rw [DehnGroup.meridian_edge, map_inv, inv_eq_one]
  have hopp : ∀ d, φ (DehnGroup.meridian P d₀ d) = 1 →
      φ (DehnGroup.meridian P d₀ (P.opp d)) = 1 := fun d hd => by
    cases ho : P.isOver d
    · have h1 := congrArg φ (DehnGroup.of_crossing P d₀ (d := P.rot d) (by
        rw [PD.isOver_rot_eq_not, ho]; rfl))
      rw [P.rot_rot, show P.opp (P.rot d) = P.rot (P.opp d) by rw [← P.rot_rot, ← P.rot_rot]] at h1
      simp only [DehnGroup.meridian, map_mul, map_inv, P.rot_rot, P.opp_opp, map_one] at h1 hd ⊢
      rwa [mul_inv_eq_one.1 hd, ← mul_assoc, mul_inv_eq_one, mul_assoc, mul_eq_left,
        inv_mul_eq_one, ← mul_inv_eq_one] at h1
    · have h1 := congrArg φ (DehnGroup.of_crossing P d₀ ho)
      rwa [map_mul, hd, one_mul, map_one, P.rot_rot] at h1
  -- the set of trivial meridians is stable along the knot
  have key : ∀ {A : Type} [Finite A] (σ : Equiv.Perm A) {Q : Set A}, Set.MapsTo σ Q Q →
      ∀ v, (∀ w, ∃ k, σ^[k] v = w) → ∀ u ∈ Q, ∀ w, w ∈ Q := fun σ Q hQ v hv u hu w => by
    obtain ⟨k, rfl⟩ := hv u
    obtain ⟨m, rfl⟩ := hv w
    refine hQ.iterate m ?_
    have h1 := (Equiv.Perm.perm_symm_mapsTo_iff_mapsTo.2 hQ).iterate k hu
    rwa [Function.LeftInverse.iterate σ.symm_apply_apply k] at h1
  have hout := key (P.toLinkDiagram o).nextVisit
    (Q := {u | φ (DehnGroup.meridian P d₀ (outDart o u)) = 1}) (fun u hu =>
      (congrArg (fun d => φ (DehnGroup.meridian P d₀ d)) ((opp_inDart o _).symm.trans
        (congrArg P.opp (inDart_nextVisit o u)))).trans (hopp _ ((hedge _).2 hu))) v hv
  obtain ⟨u, hu⟩ := exists_eq_outDart o d
  obtain ⟨w, hw⟩ := exists_eq_outDart o d'
  have h1 : φ (DehnGroup.meridian P d₀ (outDart o u)) = 1 := by
    rcases hu with rfl | rfl
    exacts [hd, (hedge _).1 hd]
  rcases hw with rfl | rfl
  exacts [hout u h1 w, (hedge _).2 (hout u h1 w)]

section Points

variable {X R : Type*} [MulAction G X] [CommRing R] {F : X} {q : X → R × R} {f : P.Dart → X}

include hg

/-- **The sum over all corners** of the octahedra of a knot diagram is `-s`, if the meridian raises
the coordinates by `(1, 0)` and the longitude raises the second one by `s`. -/
theorem sum_cornerSum_eq (hq : IsTranslated G F q)
    (hf : ∀ d y, φ (DehnGroup.meridian P d₀ d) • y = y ↔ y = f d)
    (hl : (P.toLinkDiagram o).IsWirtingerLabelling g)
    {v : Fin (P.toLinkDiagram o).numCrossings × Bool}
    (hv : ∀ w, ∃ k, (P.toLinkDiagram o).nextVisit^[k] v = w) {β κ : G}
    (hgβ : g (v.1, (P.toLinkDiagram o).outSlot v.1 v.2) = β)
    (hgκ : (P.toLinkDiagram o).upperProduct g v
      (minimalPeriod (P.toLinkDiagram o).nextVisit v) = κ) (hF : β • F = F)
    {s : R} (hβκ : ∀ y, y ≠ F → q (β • y) = q y + (1, 0) ∧ (q (κ • y)).2 = (q y).2 + s)
    {a b : X} (ha : ∀ δ : G, δ • F ≠ a) (hb : ∀ δ : G, δ • F ≠ b) :
    ∑ d, (sign d : R) * cornerSum G F q (vertices φ f a b d) = -s := by
  let w : ℕ → P.Crossing × Bool := fun j => (P.toLinkDiagram o).nextVisit^[j] v
  let U : ℕ → G := (P.toLinkDiagram o).upperProduct g v
  let K : ℕ → R := fun j => (q ((U j)⁻¹ • φ (DehnGroup.of P d₀ (outDart o (w j))) • b)).2
  have hmove : ∀ (γ : G) {y : X}, (∀ δ : G, δ • F ≠ y) → ∀ δ : G, δ • F ≠ γ • y :=
    fun γ y h δ e => h (γ⁻¹ * δ) (by rw [mul_smul, e, inv_smul_smul])
  have hne : ∀ {y : X}, (∀ δ : G, δ • F ≠ y) → y ≠ F := fun h e => h 1 (by rw [one_smul, e])
  -- the meridians in the frames `U j`
  have hU : ∀ j, φ (DehnGroup.meridian P d₀ (outDart o (w j))) = U j * β⁻¹ * (U j)⁻¹ := fun j => by
    have h := eq_mul_inv_iff_mul_eq.2
      ((outSlot_mul_upperProduct hl v j).trans (congrArg (U j * ·) hgβ))
    refine (meridian_outDart o hg (w j)).trans ((congrArg (·⁻¹) h).trans ?_)
    simp only [mul_inv_rev, inv_inv, mul_assoc]
    rfl
  have hfU : ∀ j, U j • F = f (outDart o (w j)) := fun j => by
    rw [← hf, hU, mul_smul, mul_smul, inv_smul_smul, inv_smul_eq_iff.2 hF.symm]
  have hshift : ∀ j y, (∀ δ : G, δ • F ≠ y) →
      q ((U j)⁻¹ • (φ (DehnGroup.meridian P d₀ (outDart o (w j))))⁻¹ • y) =
        q ((U j)⁻¹ • y) + (1, 0) := fun j y hy => by
    rw [hU, ← (hβκ _ (hne (hmove _ hy))).1]
    simp only [smul_smul]
    congr 2
    group
  -- every dart has a frame
  have hframe : ∀ d, ∃ α : G, α • F = f d ∧ ∀ y, (∀ δ : G, δ • F ≠ y) →
      (q (α⁻¹ • φ (DehnGroup.meridian P d₀ d) • y)).2 = (q (α⁻¹ • y)).2 := fun d => by
    obtain ⟨u, hu⟩ := exists_eq_outDart o d
    obtain ⟨j, rfl⟩ : ∃ j, w j = u := hv u
    rcases hu with rfl | rfl
    · refine ⟨U j, hfU j, fun y hy => ?_⟩
      have h := hshift j _ (hmove (φ (DehnGroup.meridian P d₀ (outDart o (w j)))) hy)
      rw [inv_smul_smul] at h
      rw [h, Prod.snd_add, add_zero]
    · refine ⟨U j, by rw [hfU, point_edge hf], fun y hy => ?_⟩
      rw [DehnGroup.meridian_edge, map_inv, hshift j y hy, Prod.snd_add, add_zero]
  have hin : ∀ j, inDart o (w (j + 1)) = P.edge (outDart o (w j)) := fun j => by
    simp only [w, iterate_succ_apply']
    exact inDart_nextVisit o _
  -- the value where the next visit begins
  have hK : ∀ j, (q ((U j)⁻¹ • φ (DehnGroup.of P d₀ (inDart o (w (j + 1)))) • b)).2 = K j :=
    fun j => by
    have h : φ (DehnGroup.of P d₀ (inDart o (w (j + 1)))) =
        (φ (DehnGroup.meridian P d₀ (outDart o (w j))))⁻¹ *
          φ (DehnGroup.of P d₀ (outDart o (w j))) := by
      rw [hin, ← map_inv, ← map_mul, ← DehnGroup.of_nextCorner P d₀ (P.edge _),
        show P.nextCorner (P.edge (outDart o (w j))) = P.rot (outDart o (w j)) from
          congrArg P.rot (P.edge_edge _)]
      simp [DehnGroup.meridian]
    rw [h, mul_smul, hshift j _ (hmove _ hb), Prod.snd_add, add_zero]
  -- the value changes at the overcrossings
  have hstep : ∀ j, (if (w (j + 1)).2 then ∑ i, (sign ((w (j + 1)).1, i) : R) *
      cornerSum G F q (vertices φ f a b ((w (j + 1)).1, i)) else 0) = K (j + 1) - K j := fun j => by
    have hUs : U (j + 1) = g ((w (j + 1)).1, 1) ^
        (P.toLinkDiagram o).longitudeExponent (w (j + 1)) * U j := rfl
    have hmer : φ (DehnGroup.meridian P d₀ (inDart o (w (j + 1)))) =
        (φ (DehnGroup.meridian P d₀ (outDart o (w j))))⁻¹ := by
      rw [hin, DehnGroup.meridian_edge, map_inv]
    cases h : (w (j + 1)).2
    · have h1 := meridian_rot_inDart o hg h
      have h2 : φ (DehnGroup.of P d₀ (outDart o (w (j + 1)))) =
          (φ (DehnGroup.meridian P d₀ (P.rot (inDart o (w (j + 1))))))⁻¹ *
            (φ (DehnGroup.meridian P d₀ (outDart o (w j))) *
              φ (DehnGroup.of P d₀ (inDart o (w (j + 1))))) := by
        rw [← inv_inv (φ (DehnGroup.meridian P d₀ (outDart o (w j)))), ← hmer, ← opp_inDart,
          ← map_inv, ← map_inv, ← map_mul, ← map_mul]
        simp [DehnGroup.meridian, P.rot_rot]
      have h3 := hshift j _ (hmove (φ (DehnGroup.meridian P d₀ (outDart o (w j))))
        (hmove (φ (DehnGroup.of P d₀ (inDart o (w (j + 1))))) hb))
      rw [inv_smul_smul] at h3
      rw [if_neg (by simp), eq_comm, sub_eq_zero, ← hK j, h3, Prod.snd_add, add_zero]
      simp only [K, hUs, h2, h1, mul_inv_rev, mul_smul, inv_smul_smul]
    · have hU' : U (j + 1) = U j := by
        rw [hUs, Canon.LinkDiagram.longitudeExponent, if_pos h, zpow_zero, one_mul]
      obtain ⟨α', hα', hN⟩ := hframe (P.rotPerm.symm (inDart o (w (j + 1))))
      rw [if_pos rfl]
      refine (sum_cornerSum_rot hq hf ha hb (d := inDart o (w (j + 1)))
        (by rw [isOver_inDart, h]) (α := U j) (by rw [hfU, hin, point_edge hf]) hα'
        (fun y hy => by rw [hmer, hshift j y hy]) hN).trans ?_
      rw [hK, opp_inDart, ← hU']
  have hsum := sum_iterate (P.toLinkDiagram o).nextVisit hv fun x : P.Crossing × Bool =>
    if x.2 then ∑ i, (sign (x.1, i) : R) * cornerSum G F q (vertices φ f a b (x.1, i)) else 0
  have hlast : K (minimalPeriod (P.toLinkDiagram o).nextVisit v) = K 0 - s := by
    have hw : w (minimalPeriod (P.toLinkDiagram o).nextVisit v) = w 0 := iterate_minimalPeriod
    have hy := hmove κ⁻¹ (hmove (φ (DehnGroup.of P d₀ (outDart o (w 0)))) hb)
    have h := (hβκ _ (hne hy)).2
    rw [smul_inv_smul] at h
    simp only [K, hw]
    rw [show U _ = κ from hgκ, show U 0 = 1 from rfl, inv_one, one_smul, h]
    ring
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (hsum.symm.trans ((Finset.sum_congr rfl fun j _ => hstep j).trans ?_))
  · exact ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun c _ => by simp)).symm
  · rw [Finset.sum_range_sub, hlast]
    ring

end Points

end KashaevVolumeConjecture.DiagramOctahedra

end
