import Canon.Other.Proofs.Lemmas.Manifold.Graph.StrandChart
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationBox

/-!
# Boxes of modifications about a point of a strand

About every inner point of a strand of projective colour there is a box for a modification, as
small as wanted, whose chart meets the graph in the axis of the box alone.

## Main results

* `Canon.ColouredTriple.exists_isModificationBox`
-/

noncomputable section

open CategoryTheory Set Function Topology
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

variable {r : ℕ} [r.AtLeastTwo] (X : ColouredTriple r)

/-- About every inner point of a strand of projective colour there is a box of a modification,
inside any neighbourhood, whose chart meets the graph in the axis of the box alone. -/
theorem exists_isModificationBox {e : X.graph.Strand}
    (hP : Projective (X.graph.strandColour e)) {t : ℝ}
    (ht : t ∈ interior (X.graph.domain e)) {U : Set X.manifold.carrier}
    (hU : U ∈ 𝓝 (X.graph.curve e t)) :
    ∃ φ, X.IsModificationBox (X.graph.strandColour e) φ ∧ range φ ⊆ U ∧
      (∀ x, φ x ∈ X.graph.image ↔ x 0 = 1 ∧ x 1 = 0) ∧ φ !₂[1, 0, 1] = X.graph.curve e t := by
  obtain ⟨φ, s, hloc, hinj, hor, hrange, himg, -, -, hs1, hs⟩ :=
    X.graph.exists_strandBox X.manifold.orientation ht hU
  refine ⟨φ, ⟨hP, hloc, hinj, hor, fun c => ?_, ?_⟩, hrange, himg, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨x, -, hx⟩
    obtain ⟨h0, h1⟩ := (himg x).1 (hx ▸ .inr (mem_iUnion.2 ⟨c, p, hp, rfl⟩))
    have e0 : x = !₂[1, 0, x 2] := by ext i; fin_cases i <;> simp [h0, h1]
    obtain ⟨hint, hval, -⟩ := hs (x 2)
    have hmem : X.graph.curve e (s (x 2)) ∈ X.graph.coupon c '' Icc 0 1 :=
      ⟨p, hp, by rw [← hval, ← e0, hx]⟩
    rcases e with i | i
    · exact X.graph.loop_notMem_coupon i _ c hmem
    · rw [show X.graph.domain (.inr i) = Icc (0 : ℝ) 1 from rfl, interior_Icc] at hint
      exact X.graph.edge_notMem_coupon i _ hint c hmem
  · have hid : ∀ (p : X.manifold.carrier) (w : EuclideanSpace ℝ (Fin 3)),
        differential (𝓡 3) (𝓡 3) id p w = w := fun p w => by
      rw [differential, mfderiv_id]
      rfl
    have hpf : planeFraming !₂[0, 0, 1] = !₂[-1, 0, 0] := by
      ext i; fin_cases i <;> simp [planeFraming]
    have key : ∀ z, (X.graph.strandColour e,
        (⟨id (X.graph.curve e (s z)), differential (𝓡 3) (𝓡 3) id (X.graph.curve e (s z))
          (X.graph.band e (s z)).2⟩ : TangentBundle (𝓡 3) X.manifold.carrier),
        (fun a : ℝ => a • differential (𝓡 3) (𝓡 3) id (X.graph.curve e (s z))
          (X.graph.velocity e (s z))) '' Ioi 0) =
        placeStrand φ (X.graph.strandColour e, !₂[1, 0, z], !₂[0, 0, 1]) := by
      intro z
      obtain ⟨-, hval, hband, a, ha, hvel⟩ := hs z
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · refine Bundle.TotalSpace.ext hval.symm (heq_of_eq ?_)
        exact ((hid _ _).trans hband.symm).trans
          (congrArg (differential (𝓡 3) (𝓡 3) φ !₂[1, 0, z]) hpf.symm)
      · simp only [hid, placeStrand]
        rw [hvel]
        simp only [smul_smul]
        ext w
        constructor
        · rintro ⟨b, hb, rfl⟩
          exact ⟨b * a, mul_pos hb ha, rfl⟩
        · rintro ⟨b, hb, rfl⟩
          exact ⟨b * a⁻¹, mul_pos hb (inv_pos.2 ha),
            by simp only; rw [mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]⟩
    ext q
    constructor
    · rintro ⟨e', t', ht', ⟨x, hx, hxe⟩, rfl⟩
      obtain ⟨h0, h1⟩ := (himg x).1 (hxe ▸ .inl (mem_iUnion.2 ⟨e', t', ht', rfl⟩))
      have e0 : x = !₂[1, 0, x 2] := by ext i; fin_cases i <;> simp [h0, h1]
      obtain ⟨hint, hval, -⟩ := hs (x 2)
      have hc : X.graph.curve e (s (x 2)) = X.graph.curve e' t' := by rw [← hval, ← e0, hxe]
      obtain ⟨rfl, hb, hv⟩ :=
        X.graph.band_velocity_eq_of_curve_eq (interior_subset hint) ht' hc
      refine ⟨_, ⟨x 2, hx.2.2, rfl⟩, (key (x 2)).symm.trans ?_⟩
      rw [hb, hv, hc]
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨e, s z, interior_subset (hs z).1, ⟨!₂[1, 0, z], ⟨⟨by simp, by simp⟩,
        ⟨by simp, by simp⟩, by simpa using hz⟩, (hs z).2.1⟩, (key z).symm⟩
  · rw [(hs 1).2.1, hs1]

end Canon.ColouredTriple

end
