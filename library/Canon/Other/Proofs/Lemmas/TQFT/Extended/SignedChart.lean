import Canon.Other.Proofs.TQFT.Extended.Submanifold

/-!
# Signed submanifolds covered by one chart

A set covered by a single chart is a submanifold, and each value of the sign gives it a signed
structure: the frames of positive coordinate determinant get that value.
-/

open Set Filter Topology

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} {S : Set V}
  {ε : Type*} [InvolutiveNeg ε]

namespace SubmanifoldChart

/-- The signed submanifold covered by one chart, on which frames of positive coordinate
determinant have the sign `a`. -/
noncomputable def toSigned (c : SubmanifoldChart d S) (hc : S ⊆ c.source) (a : ε) :
    SignedSubmanifold ε d V where
  carrier := S
  HasSign p w b := IsTangentFrame S p w ∧
    (0 < (c.coordMatrix p w).det ∧ b = a ∨ (c.coordMatrix p w).det < 0 ∧ b = -a)
  isSubmanifold p hp := ⟨c, hc hp⟩
  isTangentFrame h := h.1
  existsUnique_hasSign {p w} hw := by
    rcases (c.det_coordMatrix_ne_zero ⟨hw.1, hc hw.1⟩ hw).lt_or_gt with h | h <;>
      simp [hw, h, h.not_gt]
  hasSign_of_det_pos {p w b A} h hA := by
    refine ⟨⟨h.1.1, linearIndependent_frameComb h.1.2.1 hA.ne',
      fun i ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (h.1.2.2 j)⟩, ?_⟩
    rw [c.coordMatrix_frameComb, Matrix.det_mul]
    rcases h.2 with ⟨h', rfl⟩ | ⟨h', rfl⟩
    · exact Or.inl ⟨mul_pos hA h', rfl⟩
    · exact Or.inr ⟨mul_neg_of_pos_of_neg hA h', rfl⟩
  hasSign_of_det_neg {p w b A} h hA := by
    refine ⟨⟨h.1.1, linearIndependent_frameComb h.1.2.1 hA.ne,
      fun i ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (h.1.2.2 j)⟩, ?_⟩
    rw [c.coordMatrix_frameComb, Matrix.det_mul]
    rcases h.2 with ⟨h', rfl⟩ | ⟨h', rfl⟩
    · exact Or.inr ⟨mul_neg_of_neg_of_pos hA h', rfl⟩
    · exact Or.inl ⟨mul_pos_of_neg_of_neg hA h', neg_neg a⟩
  eventually_hasSign {p w b} h := by
    rw [eventually_nhdsWithin_iff]
    have hd : ContinuousAt (fun x : V × (Fin d → V) ↦ (c.coordMatrix x.1 x.2).det) (p, w) :=
      c.continuousOn_det_coordMatrix.continuousAt
        ((c.isOpen_source.prod isOpen_univ).mem_nhds ⟨hc h.1.1, trivial⟩)
    rcases h.2 with ⟨h', hb⟩ | ⟨h', hb⟩
    · filter_upwards [hd.eventually (eventually_gt_nhds h')] with x hx hxS
      exact ⟨hxS, Or.inl ⟨hx, hb⟩⟩
    · filter_upwards [hd.eventually (eventually_lt_nhds h')] with x hx hxS
      exact ⟨hxS, Or.inr ⟨hx, hb⟩⟩

/-- In the structure covered by one chart a frame of positive coordinate determinant has the
chosen sign. -/
theorem hasSign_toSigned (c : SubmanifoldChart d S) (hc : S ⊆ c.source) (a : ε) {p : V}
    {w : Fin d → V} (hw : IsTangentFrame S p w) (h : 0 < (c.coordMatrix p w).det) :
    (c.toSigned hc a).HasSign p w a :=
  ⟨hw, Or.inl ⟨h, rfl⟩⟩

/-- The coordinate frame of the covering chart has the chosen sign. -/
theorem hasSign_toSigned_frame (c : SubmanifoldChart d S) (hc : S ⊆ c.source) (a : ε) {p : V}
    (hp : p ∈ S) : (c.toSigned hc a).HasSign p (c.frame p) a :=
  c.hasSign_toSigned hc a (c.isTangentFrame_frame ⟨hp, hc hp⟩)
    (by simp [c.coordMatrix_frame ⟨hp, hc hp⟩])

end SubmanifoldChart

end Canon
