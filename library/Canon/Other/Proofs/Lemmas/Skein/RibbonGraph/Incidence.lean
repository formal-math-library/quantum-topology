import Canon.Other.Proofs.Lemmas.Manifold.Curve.Reparam
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces

/-!
# How the pieces of a ribbon graph meet

Two parameters of one point of the strands of a ribbon graph belong to one strand and differ by a
period, and a point of a strand on a coupon is an end of an arc at one of the places. The strands
are smooth, and immersed with a framing nowhere tangent to them.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (T : EmbeddedRibbonGraph κ Coupon I M)

/-- The parameters of a strand have unique derivatives. -/
lemma uniqueMDiffOn_domain (e : T.Strand) : UniqueMDiffOn 𝓘(ℝ) (T.domain e) := by
  rcases e with i | i
  exacts [uniqueMDiffOn_univ, (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn]

/-- A strand with its framing is smooth. -/
lemma contMDiffOn_band (e : T.Strand) :
    ContMDiffOn 𝓘(ℝ) I.tangent ∞ (T.band e) (T.domain e) := by
  rcases e with i | i
  exacts [(T.isFramedLinkBand.smooth i).contMDiffOn, T.smooth_edge i]

/-- The core of a strand is smooth. -/
lemma contMDiffOn_curve (e : T.Strand) : ContMDiffOn 𝓘(ℝ) I ∞ (T.curve e) (T.domain e) :=
  (Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp_contMDiffOn
    (T.contMDiffOn_band e)

/-- The velocity and the framing of a strand are independent. -/
lemma linearIndependent_band (e : T.Strand) {t : ℝ} (ht : t ∈ T.domain e) :
    LinearIndependent ℝ ![(T.velocity e t : E), ((T.band e t).2 : E)] := by
  rcases e with i | i
  · have := T.isFramedLinkBand.independent i t
    simp only [curveVelocity, ← mfderivWithin_univ] at this
    exact this
  · exact T.independent_edge i t ht

/-- A closed strand repeats itself at integer shifts. -/
lemma band_inl_add_int (i : Fin T.numLoops) (t : ℝ) (k : ℤ) :
    T.band (Sum.inl i) (t + k) = T.band (Sum.inl i) t := by
  show T.loop i (t + k) = T.loop i t
  simpa using (T.isFramedLinkBand.periodic i).int_mul k t

/-- Two parameters of one point of the strands differ by a period of one strand. -/
lemma exists_shift_of_curve_eq {e e' : T.Strand} {t t' : ℝ} (ht : t ∈ T.domain e)
    (ht' : t' ∈ T.domain e') (h : T.curve e t = T.curve e' t') :
    e = e' ∧ ∃ k : ℤ, t' = t + k ∧ (∀ i, e = Sum.inr i → k = 0) ∧
      T.band e' t' = T.band e t := by
  rcases e with i | i <;> rcases e' with j | j
  · obtain ⟨rfl, k, rfl⟩ := T.isFramedLinkBand.injective i j t t' h
    exact ⟨rfl, k, rfl, fun _ hi => (Sum.inl_ne_inr hi).elim, T.band_inl_add_int i t k⟩
  · exact absurd h (T.loop_ne_edge i j t t' ht')
  · exact absurd h.symm (T.loop_ne_edge j i t' t ht)
  · have := T.injOn_edge (x₁ := (i, t)) (x₂ := (j, t')) ht ht' h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 this
    exact ⟨rfl, 0, by simp, fun _ _ => rfl, rfl⟩

/-- Strands through one point have one framing there. -/
lemma band_eq_of_curve_eq {e e' : T.Strand} {t t' : ℝ} (ht : t ∈ T.domain e)
    (ht' : t' ∈ T.domain e') (h : T.curve e t = T.curve e' t') : T.band e t = T.band e' t' :=
  let ⟨_, _, _, _, hb⟩ := T.exists_shift_of_curve_eq ht ht' h
  hb.symm

/-- Strands through one point have one velocity there. -/
lemma velocity_eq_of_curve_eq {e e' : T.Strand} {t t' : ℝ} (ht : t ∈ T.domain e)
    (ht' : t' ∈ T.domain e') (h : T.curve e t = T.curve e' t') :
    (T.velocity e t : E) = T.velocity e' t' := by
  obtain ⟨rfl, k, rfl, hk, -⟩ := T.exists_shift_of_curve_eq ht ht' h
  rcases e with i | i
  · have hd : DifferentiableAt ℝ (fun u : ℝ => u + k) t := by fun_prop
    have := mfderivWithin_curve_of_eventuallyEq (γ := T.curve (Sum.inl i))
      (g := T.curve (Sum.inl i)) (v := fun u : ℝ => u + k) (S := univ) (T := univ) (t := t)
      (((T.isFramedLinkBand.contMDiff_proj i).mdifferentiable (by simp) _).mdifferentiableWithinAt)
      hd.differentiableWithinAt uniqueDiffWithinAt_univ (mem_univ t)
      (Filter.Eventually.of_forall fun u => ⟨mem_univ _,
        congrArg Bundle.TotalSpace.proj (T.band_inl_add_int i u k).symm⟩)
    rw [derivWithin_univ, deriv_add_const, deriv_id'', one_smul] at this
    exact this
  · rw [hk i rfl, Int.cast_zero, add_zero]

/-- A point of a strand on a coupon is an end of an arc at a place of the coupon. -/
lemma exists_port_of_curve_eq_coupon {e : T.Strand} {t : ℝ} (ht : t ∈ T.domain e)
    {c : Fin T.numCoupons} {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1)
    (h : T.curve e t = T.coupon c p) :
    ∃ (i : Fin T.numEdges) (b : Fin 2) (q : (T.label c).Port), e = Sum.inr i ∧
      t = ((b : ℕ) : ℝ) ∧ T.endpoint (i, b) = Sum.inl ⟨c, q⟩ ∧
      p = (T.label c).portPoint q := by
  rcases e with i | i
  · exact absurd ⟨p, hp, h.symm⟩ (T.loop_notMem_coupon i t c)
  obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact ⟨0, by simp [h0]⟩
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · exact ⟨1, by simp [h1]⟩
    exact absurd ⟨p, hp, h.symm⟩ (T.edge_notMem_coupon i t ⟨h0, h1⟩ c)
  rcases hx : T.endpoint (i, b) with ⟨c', q⟩ | k
  · obtain ⟨-, -, hat, -⟩ := T.attached i b c' q hx
    have := T.injOn_coupon (x₁ := (c, p)) (x₂ := (c', (T.label c').portPoint q)) hp
      ((T.label c').portPoint_mem q) (h.symm.trans hat)
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨i, b, q, rfl, rfl, hx, rfl⟩
  · exact absurd ⟨p, hp, h.symm⟩ (T.end_notMem_coupon i b k hx c)

/-- In a graph without free ends every end is at a place. -/
lemma exists_endpoint_eq_inl (h : T.numEnds = 0) (q : Fin T.numEdges × Fin 2) :
    ∃ x, T.endpoint q = Sum.inl x := by
  rcases hx : T.endpoint q with x | k
  exacts [⟨x, rfl⟩, (Fin.cast h k).elim0]

end Canon.EmbeddedRibbonGraph

end
