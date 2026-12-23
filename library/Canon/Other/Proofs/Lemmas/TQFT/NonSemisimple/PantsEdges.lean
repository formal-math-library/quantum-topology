import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Line
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsFaces
import Canon.Other.Proofs.TQFT.NonSemisimple.Pants

/-!
# The arcs of a pair of pants

The graph of any pants has the arcs of the round pants: over each arc of `Canon.RoundPants` lies
one arc of the same colour and direction, with the same ends on the spheres and an end on the
same side of the coupon, at the same port when the two degrees differ.

## Main results

* `Canon.UnrolledWeightModule.lineModule_injective`
* `Canon.DecoratedCobordism.IsPants.exists_edgeEquiv`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

open UnrolledQuantumGroup in
/-- One-dimensional modules of different indices differ: `H` acts by different scalars. -/
theorem lineModule_injective : Injective (lineModule r) := by
  intro a b h
  have key : ∀ (X : UnrolledWeightModule r), X = lineModule r b →
      ∀ x : X.obj, X.obj.action H x = ((b : ℂ) * r) • x := by
    rintro _ rfl x
    rw [lineModule_action, lineCharacter, lift_H]
  have h1 := key _ h (1 : ℂ)
  change lineCharacter r a H • (1 : ℂ) = _ at h1
  rw [lineCharacter, lift_H] at h1
  have h2 : ((a : ℂ) * r) * 1 = ((b : ℂ) * r) * 1 := h1
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  rw [mul_one, mul_one] at h2
  exact_mod_cast mul_right_cancel₀ hr h2

end UnrolledWeightModule

namespace RoundPants

variable (k l : ℤ) (r : ℕ) [r.AtLeastTwo]

/-- The side of a port of the coupon is that given by the direction of its arc. -/
theorem portPoint_snd {b : Fin 2} (p : (label k l r).Port)
    (h : decide (b = 1) = (label k l r).arrives p) :
    ((label k l r).portPoint p).2 = if b = 1 then 0 else 1 := by
  rcases p with j | j
  · have hj : ((label k l r).bottom.get j).2 = true := by
      simp [UnrolledWeightModule.lineFusionLabel, UnrolledWeightModule.lineEnds]
    simp only [CouponLabel.arrives, Sum.elim_inl, hj, decide_eq_true_eq] at h
    simp [CouponLabel.portPoint, h]
  · have hj : ((label k l r).top.get j).2 = true := by
      simp [UnrolledWeightModule.lineFusionLabel, UnrolledWeightModule.lineEnds]
    simp only [CouponLabel.arrives, Sum.elim_inr, hj, Bool.not_true, decide_eq_false_iff_not] at h
    simp [CouponLabel.portPoint, h]

/-- For different degrees a port is determined by its side and its end. -/
theorem eq_of_portEnd_eq (hkl : k ≠ l) {p q : (label k l r).Port}
    (hside : ((label k l r).portPoint p).2 = ((label k l r).portPoint q).2)
    (h : (label k l r).portEnd p = (label k l r).portEnd q) : p = q := by
  rcases p with a | a <;> rcases q with b | b
  · have ha := a.isLt
    have hb := b.isLt
    have hlen : (label k l r).bottom.length ≤ 1 := by rw [label_bottom]; split <;> simp
    exact congrArg Sum.inl (Fin.ext (by omega))
  · simp [CouponLabel.portPoint] at hside
  · simp [CouponLabel.portPoint] at hside
  · refine congrArg Sum.inr ((List.Nodup.injective_get ?_) h)
    have hm : Injective fun j : ℤ ↦
        ((UnrolledWeightModule.lineModule r (if Even r then j else 2 * j), true) :
          TangleEnd (UnrolledWeightModule r)) := fun x y e ↦ by
      have := UnrolledWeightModule.lineModule_injective (congrArg Prod.fst e)
      split at this <;> omega
    have hnd : ([l, k].filter (· ≠ 0)).Nodup := List.Nodup.filter _ (by simp [hkl.symm])
    simpa [UnrolledWeightModule.lineFusionLabel, UnrolledWeightModule.lineEnds, Function.comp_def]
      using hnd.map hm

/-- An arc whose two ends are free is one of the three arcs between spheres. -/
theorem slot_lt_three {i : Fin (slots k l).length} {x y}
    (hx : endpoint k l r (i, 0) = Sum.inr x) (hy : endpoint k l r (i, 1) = Sum.inr y) :
    slot k l i = 0 ∨ slot k l i = 1 ∨ slot k l i = 2 := by
  rw [endpoint_eq_iff] at hx hy
  have h : ∀ p, sphereEnd p ≠ (3, 1) ∧ sphereEnd p ≠ (4, 0) ∧ sphereEnd p ≠ (5, 0) := by decide
  have h0 := h (pointSite k l r (endEquiv k l r x))
  have h1 := h (pointSite k l r (endEquiv k l r y))
  change sphereEnd _ = _ at hx hy
  rw [hx] at h0
  rw [hy] at h1
  generalize slot k l i = s at h0 h1 ⊢
  obtain rfl | rfl | rfl | rfl | rfl | rfl := fin_six s <;> simp at h0 h1 ⊢

/-- Every arc has a free end. -/
theorem exists_endpoint_inr (i : Fin (slots k l).length) :
    ∃ b x, endpoint k l r (i, b) = Sum.inr x := by
  rcases h : endpoint k l r (i, 0) with c | x
  · exact ⟨_, exists_endpoint_swap k l r h⟩
  · exact ⟨0, x, h⟩

end RoundPants

namespace DecoratedCobordism

open DecoratedSurface (gradingSphere)
open RoundPants (slots slot colour offset core)

variable {r : ℕ} [r.AtLeastTwo] {k l n : ℤ}
  {M : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
    (gradingSphere r n)}

/-- The arcs of pants lie over those of the round pants: the same colours and directions, the
same free ends in space, the ends at the coupon on the same sides and, for different degrees,
at the same ports. -/
theorem IsPants.exists_edgeEquiv (hM : M.IsPants k l) {ι : M.Carrier → EuclideanSpace ℝ (Fin 3)}
    (hι : M.IsPlanarIn RoundPants.region ι)
    (hl₁ : ∀ x, ι (M.bordism.inFace (Sum.inl x)) = !₂[-2, 0, 0] + Subtype.val x)
    (hr₁ : ∀ x, ι (M.bordism.inFace (Sum.inr x)) = !₂[2, 0, 0] + Subtype.val x)
    (ho : ∀ y, ι (M.bordism.outFace y) = (4 : ℝ) • Subtype.val y)
    (h₀ : M.HasArc ι !₂[-16 / 5, 0, 12 / 5] !₂[-14 / 5, 0, 3 / 5])
    (h₁ : M.HasArc ι !₂[-6 / 5, 0, 3 / 5] !₂[6 / 5, 0, 3 / 5])
    (h₂ : M.HasArc ι !₂[14 / 5, 0, 3 / 5] !₂[16 / 5, 0, 12 / 5]) :
    ∃ e : Fin (slots k l).length ≃ Fin M.graph.numEdges, ∀ i,
      M.graph.edgeColour (e i) = colour k l r (slot k l i) ∧ ∀ b : Fin 2,
        (∀ x, RoundPants.endpoint k l r (i, b) = Sum.inr x →
          ∃ x', M.graph.endpoint (e i, b) = Sum.inr x' ∧
            ι (M.graph.edge (e i) ((b : ℕ) : ℝ)).proj =
              core (offset k l) (slot k l i) ((b : ℕ) : ℝ)) ∧
        ∀ c p, RoundPants.endpoint k l r (i, b) = Sum.inl ⟨c, p⟩ →
          ∃ c' p', M.graph.endpoint (e i, b) = Sum.inl ⟨c', p'⟩ ∧
            ((M.graph.label c').portPoint p').2 = ((RoundPants.label k l r).portPoint p).2 ∧
            (k ≠ l →
              (M.graph.label c').portPoint p' = (RoundPants.label k l r).portPoint p) := by
  obtain ⟨rfl, -, -, -, hnum, ⟨_, hlabel⟩, hfree, -⟩ := hM
  have hin : ∀ (p : (RoundPants.source k l r).surface.carrier),
      ι (M.bordism.inFace p) = RoundPants.domain.val (RoundPants.bordism.inFace p) := by
    rintro (p | p)
    · exact (hl₁ p).trans (RoundPants.val_inFace_inl p).symm
    · exact (hr₁ p).trans (RoundPants.val_inFace_inr p).symm
  have hout : ∀ (p : (RoundPants.target k l r).surface.carrier),
      ι (M.bordism.outFace p) = RoundPants.domain.val (RoundPants.bordism.outFace p) :=
    fun p ↦ (ho p).trans (RoundPants.val_outFace p).symm
  -- a free end of the round pants and the end of `M` at the same marked point
  have hfin : ∀ a b : Fin 2, decide (a = 1) = decide (b = 1) → a = b := by decide
  have hfin' : ∀ a b : Fin 2, decide (a = 0) = decide (b = 0) → a = b := by decide
  have hJ : ∀ x, ∃ j, ∀ i b, RoundPants.endpoint k l r (i, b) = Sum.inr x →
      M.graph.endpoint (j, b) =
          Sum.inr (M.endEquiv.symm (RoundPants.endEquiv k l r x)) ∧
        M.graph.edgeColour j = colour k l r (slot k l i) ∧
        ι (M.graph.edge j ((b : ℕ) : ℝ)).proj =
          core (offset k l) (slot k l i) ((b : ℕ) : ℝ) := by
    intro x
    obtain ⟨⟨j, b'⟩, hj⟩ :=
      M.graph.endpoint.surjective (Sum.inr (M.endEquiv.symm (RoundPants.endEquiv k l r x)))
    refine ⟨j, fun i b hib ↦ ?_⟩
    have hm := M.isMarkedEnd j b' _ hj
    have hm₀ := RoundPants.isMarkedEnd_endEquiv k l r i b x hib
    rw [Equiv.apply_symm_apply] at hm
    have hval := RoundPants.val_band (RoundPants.offset_mem k l) (i := slot k l i)
      (t := ((b : ℕ) : ℝ))
      ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
    rcases hz : RoundPants.endEquiv k l r x with p | p <;> rw [hz] at hm hm₀
    · obtain rfl : b' = b := hfin _ _ (hm.2.trans hm₀.2.symm)
      refine ⟨hz ▸ hj, hm.1.1.trans hm₀.1.1.symm, ?_⟩
      exact (congrArg ι hm.1.2.1).trans
        ((hin _).trans ((congrArg RoundPants.domain.val hm₀.1.2.1.symm).trans hval))
    · obtain rfl : b' = b := hfin' _ _ (hm.2.trans hm₀.2.symm)
      refine ⟨hz ▸ hj, hm.1.1.trans hm₀.1.1.symm, ?_⟩
      exact (congrArg ι hm.1.2.1).trans
        ((hout _).trans ((congrArg RoundPants.domain.val hm₀.1.2.1.symm).trans hval))
  choose J hJ using hJ
  have hat : ∀ j j' (b b' : Fin 2),
      ι (M.graph.edge j ((b : ℕ) : ℝ)).proj = ι (M.graph.edge j' ((b' : ℕ) : ℝ)).proj →
        j = j' := fun j j' b b' h ↦ by
    have hb : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b ↦
      ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
    exact congrArg Prod.fst (M.graph.injOn_edge (x₁ := (j, ((b : ℕ) : ℝ))) (hb b)
      (x₂ := (j', ((b' : ℕ) : ℝ))) (hb b') (hι.2.1 h))
  -- the two ends of an arc between spheres give one arc
  have hJJ : ∀ i b b' x x', RoundPants.endpoint k l r (i, b) = Sum.inr x →
      RoundPants.endpoint k l r (i, b') = Sum.inr x' → J x = J x' := by
    intro i b b' x x' hx hx'
    rcases eq_or_ne b b' with rfl | hne
    · rw [Sum.inr.inj (hx.symm.trans hx')]
    suffices key : ∀ x y, RoundPants.endpoint k l r (i, 0) = Sum.inr x →
        RoundPants.endpoint k l r (i, 1) = Sum.inr y → J x = J y by
      fin_cases b <;> fin_cases b' <;>
        first | exact absurd rfl hne | exact key _ _ hx hx' | exact (key _ _ hx' hx).symm
    intro x y hx hy
    obtain ⟨j, hj0, hj1⟩ : ∃ j, ι (M.graph.edge j 0).proj = core (offset k l) (slot k l i) 0 ∧
        ι (M.graph.edge j 1).proj = core (offset k l) (slot k l i) 1 := by
      obtain ⟨⟨a₀, a₁⟩, ⟨b₀, b₁⟩, c₀, c₁⟩ := RoundPants.core_endpoints (offset k l)
      rcases RoundPants.slot_lt_three k l r hx hy with e | e | e <;> rw [e]
      · rw [a₀, a₁]; exact h₀
      · rw [b₀, b₁]; exact h₁
      · rw [c₀, c₁]; exact h₂
    have e₀ : j = J x :=
      hat j _ 0 0 (by simpa using hj0.trans (by simpa using (hJ x i 0 hx).2.2.symm))
    have e₁ : j = J y :=
      hat j _ 1 1 (by simpa using hj1.trans (by simpa using (hJ y i 1 hy).2.2.symm))
    exact e₀.symm.trans e₁
  choose b₀ x₀ hx₀ using RoundPants.exists_endpoint_inr k l r
  have hsurj : ∀ j b f, M.graph.endpoint (j, b) = Sum.inr f → ∃ i x,
      RoundPants.endpoint k l r (i, b) = Sum.inr x ∧ J (x₀ i) = j := by
    intro j b f hf
    obtain ⟨⟨i, b'⟩, hi⟩ := (RoundPants.endpoint k l r).surjective
      (Sum.inr ((RoundPants.endEquiv k l r).symm (M.endEquiv f)))
    have hh := (hJ _ i b' hi).1
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, ← hf] at hh
    obtain ⟨hj, rfl⟩ := Prod.ext_iff.1 (M.graph.endpoint.injective hh)
    exact ⟨i, _, hi, (hJJ i _ _ _ _ (hx₀ i) hi).trans hj⟩
  have hbij : Bijective fun i ↦ J (x₀ i) := by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun j ↦ ?_, ?_⟩
    · obtain ⟨b, f, hf⟩ : ∃ b f, M.graph.endpoint (j, b) = Sum.inr f := by
        rcases h : M.graph.endpoint (j, 0) with c | f
        · exact ⟨_, hfree j 0 c h⟩
        · exact ⟨0, f, h⟩
      obtain ⟨i, -, -, hi⟩ := hsurj j b f hf
      exact ⟨i, hi⟩
    · simp only [Fintype.card_fin]
      rw [RoundPants.length_slots, hnum]
  refine ⟨Equiv.ofBijective _ hbij, fun i ↦ ⟨(hJ _ i _ (hx₀ i)).2.1, fun b ↦ ⟨?_, ?_⟩⟩⟩
  · intro x hx
    show ∃ x', M.graph.endpoint (J (x₀ i), b) = Sum.inr x' ∧
      ι (M.graph.edge (J (x₀ i)) ((b : ℕ) : ℝ)).proj = _
    rw [hJJ i _ _ _ _ (hx₀ i) hx]
    exact ⟨_, (hJ x i b hx).1, (hJ x i b hx).2.2⟩
  · intro c p hp
    show ∃ c' p', M.graph.endpoint (J (x₀ i), b) = Sum.inl ⟨c', p'⟩ ∧ _
    rcases hend : M.graph.endpoint (J (x₀ i), b) with ⟨c', p'⟩ | f
    · refine ⟨c', p', rfl, ?_⟩
      obtain ⟨hcol, hdir, -⟩ := M.graph.attached _ _ _ _ hend
      obtain ⟨hcol₀, hdir₀, -⟩ := (RoundPants.graph k l r).attached i b c p hp
      have hcolour : ((M.graph.label c').portEnd p').1 = ((RoundPants.label k l r).portEnd p).1 :=
        hcol.symm.trans ((hJ _ i _ (hx₀ i)).2.1.trans hcol₀)
      clear hend hcol
      generalize hL : M.graph.label c' = L at p' hdir hcolour
      obtain rfl : L = RoundPants.label k l r := hL.symm.trans (hlabel c')
      have hside := (RoundPants.portPoint_snd k l r p' hdir).trans
        (RoundPants.portPoint_snd k l r p hdir₀).symm
      refine ⟨hside, fun hkl ↦ congrArg _ (RoundPants.eq_of_portEnd_eq k l r hkl hside ?_)⟩
      have htrue : ∀ q, ((RoundPants.label k l r).portEnd q).2 = true := by
        rintro (q | q) <;>
          simp [CouponLabel.portEnd, UnrolledWeightModule.lineFusionLabel,
            UnrolledWeightModule.lineEnds]
      exact Prod.ext hcolour ((htrue p').trans (htrue p).symm)
    · obtain ⟨i', x', hi', hJi⟩ := hsurj _ b f hend
      rw [hbij.1 hJi, hp] at hi'
      cases hi'

end DecoratedCobordism

end Canon

end
