/-
The parity kernel of two systems bounding discs in the sides of a splitting.
-/
import Canon.Bridge.Proofs.Kuperberg.Realisation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Invariance.SystemValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Uniqueness
import Canon.Trisection.Proofs.Move.SignValue

/-!
# The parity kernel is an invariant of the split manifold

Two transverse maximal cut systems that bound discs in the sides of a Heegaard splitting give a
node of the split manifold, so the size of their parity kernel is Kuperberg's invariant of the
group with two elements.

## Main results

* `HandleCalculus.parityKernel_eq_of_boundingCircles`.
-/

open Set Function Module Topology Metric Canon Canon.CodeValue Canon.Kuperberg
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {g : ℕ} {F : ClosedOrientedManifold 2}

/-- A curve meets a point once in a period. -/
theorem eq_of_mem_Ico {γ : SimpleClosedCurve (𝓡 2) F.carrier} {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) (h : γ s = γ t) : s = t := by
  obtain ⟨n, hn⟩ := γ.injective_mod s t h
  have h1 : (n : ℝ) < 1 := by linarith [ht.2, hs.1]
  have h2 : -1 < (n : ℝ) := by linarith [ht.1, hs.2]
  have hn0 : n = 0 := by
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  rw [hn, hn0, Int.cast_zero, add_zero]

/-- The value of two systems for the group with two elements is `2 ^ g` times the parity
kernel. -/
theorem isCurveValue_signGroup {a b : Fin g → SimpleClosedCurve (𝓡 2) F.carrier} {z : ℂ}
    (hz : (codeValue ℂ (MonoidAlgebra ℂ SignGroup)).IsCurveValue F.orientation a b z) :
    z = 2 ^ g * (parityKernel (crossingParity (fun i => (a i).range) fun j => (b j).range) : ℂ) :=
  by
  classical
  obtain ⟨n, upper, lower, pos, tA, tB, hc, rfl⟩ := hz
  have hs : CrossingCode.IsSimple ⟨upper, lower, pos⟩ :=
    IsCrossingCode.isSimple (c := ⟨upper, lower, pos⟩) hc
  choose iA hiA using hc.existsUnique_lower
  choose iB hiB using hc.existsUnique_upper
  have hA : ∀ i p, p ∈ lower i ↔ iA p = i := fun i p =>
    ⟨fun h => ((hiA p).2 i h).symm, fun h => h ▸ (hiA p).1⟩
  have hB : ∀ i p, p ∈ upper i ↔ iB p = i := fun i p =>
    ⟨fun h => ((hiB p).2 i h).symm, fun h => h ▸ (hiB p).1⟩
  have hcard : ∀ i j, Nat.card {p // iA p = i ∧ iB p = j} =
      Nat.card ↥((a i).range ∩ (b j).range) := fun i j => by
    have hmem : ∀ p : {p // iA p = i ∧ iB p = j}, a i (tA p.1) ∈ (a i).range ∩ (b j).range :=
      fun p => ⟨mem_range_self _, _,
        hc.eq_point j i p.1 ((hB _ _).2 p.2.2) ((hA _ _).2 p.2.1)⟩
    refine Nat.card_congr
      (Equiv.ofBijective (fun p => ⟨_, hmem p⟩) ⟨fun p q e => ?_, fun x => ?_⟩)
    · obtain ⟨r, -, hr⟩ := hc.existsUnique_crossing j i _ (hc.mem_Ico p.1).2 _ (hc.mem_Ico p.1).1
        (hc.eq_point j i p.1 ((hB _ _).2 p.2.2) ((hA _ _).2 p.2.1))
      have e1 : tA q.1 = tA p.1 :=
        eq_of_mem_Ico (γ := a i) (hc.mem_Ico q.1).1 (hc.mem_Ico p.1).1 (congrArg Subtype.val e).symm
      have e2 : tB q.1 = tB p.1 := eq_of_mem_Ico (γ := b j) (hc.mem_Ico q.1).2 (hc.mem_Ico p.1).2
        (by rw [hc.eq_point j i q.1 ((hB _ _).2 q.2.2) ((hA _ _).2 q.2.1),
          hc.eq_point j i p.1 ((hB _ _).2 p.2.2) ((hA _ _).2 p.2.1), e1])
      exact Subtype.ext ((hr p.1 ⟨(hB _ _).2 p.2.2, (hA _ _).2 p.2.1, rfl, rfl⟩).trans
        (hr q.1 ⟨(hB _ _).2 q.2.2, (hA _ _).2 q.2.1, e2, e1⟩).symm)
    · obtain ⟨⟨u, hu⟩, v, hv⟩ := x.2
      obtain ⟨s, hs', es⟩ := (a i).periodic.exists_mem_Ico₀ one_pos u
      obtain ⟨t, ht, et⟩ := (b j).periodic.exists_mem_Ico₀ one_pos v
      obtain ⟨p, ⟨hpB, hpA, -, hps⟩, -⟩ := hc.existsUnique_crossing j i t ht s hs'
        (et.symm.trans (hv.trans (hu.symm.trans es)))
      exact ⟨⟨p, (hA _ _).1 hpA, (hB _ _).1 hpB⟩,
        Subtype.ext ((congrArg (a i) hps).trans (es.symm.trans hu))⟩
  show codeContraction ℂ (MonoidAlgebra ℂ SignGroup) ⟨upper, lower, pos⟩ = _
  rw [codeContraction, circleContraction_signGroup upper lower pos hs hA, parityKernel]
  congr 3
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Pi.zero_apply,
    vecMul_crossingParity iA iB hcard]
  refine forall_congr' fun j => ?_
  rw [show (upper j).toFinset = Finset.univ.filter fun p => iB p = j by ext p; simp [hB]]

variable [ConnectedSpace F.carrier]

/-- **The parity kernel is the invariant.**  If every orientation of the split manifold has the
invariant `K`, then the parity kernel of two transverse systems bounding discs in the sides has
size `K`. -/
theorem parityKernel_eq_of_boundingCircles (a b : CutVertex g F.carrier)
    (hab : ∀ i j, (a.curve i).IsTransverse (b.curve j)) {T : ClosedOrientedManifold 3}
    {ι : F.carrier → T.carrier} (hι : IsEmbedding ι) {U V : Set T.carrier}
    (h : IsHeegaardSplitting g U V) (hr : range ι = U ∩ V)
    (ha : ∀ i, ∃ (α : Circle → T.carrier) (D : C(closedBall (0 : ℂ) 1, U)), IsEmbedding α ∧
      ι '' (a.curve i).range = range α ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : T.carrier) = α u)
    (hb : ∀ i, ∃ (β : Circle → T.carrier) (D : C(closedBall (0 : ℂ) 1, V)), IsEmbedding β ∧
      ι '' (b.curve i).range = range β ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : T.carrier) = β u)
    {K : ℂ} (hK : IsKuperbergInvariant ℂ (MonoidAlgebra ℂ SignGroup) T K)
    (hK' : IsKuperbergInvariant ℂ (MonoidAlgebra ℂ SignGroup) T.reverse K) :
    (parityKernel (crossingParity (fun i => (a.curve i).range) fun j => (b.curve j).range) : ℂ) =
      K := by
  obtain ⟨z, hz⟩ := exists_isCurveValue (E := codeValue ℂ (MonoidAlgebra ℂ SignGroup))
    F.orientation (pairwise_disjoint_curve a) (pairwise_disjoint_curve b) fun i j => hab j i
  obtain ⟨M, N, φ, Ψ, hφ, hsM, hU, hV, -⟩ :=
    a.exists_node_of_boundingCircles b hι h hr ha hb
  have : ConnectedSpace M.carrier := by
    have := hK.connectedSpace
    exact Ψ.symm.surjective.connectedSpace Ψ.symm.continuous
  have := hK.connectedSpace
  have key : ((finrank ℂ (MonoidAlgebra ℂ SignGroup) : ℂ) ^ g)⁻¹ * z = K := by
    rcases isTopologicallyOrientationPreserving_or_neg_of_homeomorph Ψ with hΨ | hΨ
    · obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_homeomorph M.orientation T.orientation Ψ hΨ
      exact (isKuperbergInvariant_of_node hz hab N φ hφ Φ hΦ hsM hU hV).unique hK
    · obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_homeomorph M.orientation (-T.orientation) Ψ hΨ
      exact (isKuperbergInvariant_of_node (M' := T.reverse) hz hab N φ hφ Φ hΦ hsM hU hV).unique
        hK'
  rw [← key, finrank_signAlgebra, isCurveValue_signGroup hz, Nat.cast_two,
    inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]

end HandleCalculus

end
