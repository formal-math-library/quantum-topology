import Canon.Lemmas.FurtherTheory.SingularSoergel.UnitCrossing
import Canon.Soergel.Singular.BraidComplex.Witnesses.Equivalence

/-!
# A crossing of colours one

On the complex of a crossing of colours one, of either sign, the variables of the two ends of a
strand are homotopic: the differential of the crossing of the other sign is a homotopy.
-/

noncomputable section

namespace Soergel.BraidComplexSanity

open Singular GradedBimoduleComplex FurtherTheory.SingularSoergel TensorProduct

variable {k : Type} [CommRing k]

variable (k) in
/-- The differential of the negative crossing as a map of the positive one. -/
def backward : (positiveCrossing k 1 1).carrier →ₗ[k] (positiveCrossing k 1 1).carrier :=
  negativeD k 1 1

/-- The two differentials of a crossing of colours one are homotopies between the variables of the
two ends of a strand. -/
theorem d_backward (m : (positiveCrossing k 1 1).carrier) :
    (positiveCrossing k 1 1).d (backward k m) + backward k ((positiveCrossing k 1 1).d m) =
      (positiveCrossing k 1 1).xl (.inr 0) m - (positiveCrossing k 1 1).xr (.inl 0) m :=
  positiveD_add_negativeD m

/-- The pieces of the complexes of the two crossings. -/
theorem positive_piece_eq (p h : ℤ) (m : CrossingModule k 1 1) :
    m ∈ (positiveCrossing k 1 1).piece p h ↔
      m ∈ (negativeCrossing k 1 1).piece (p + 2 * h) (-h) := by
  refine Internal.mem_placedPiece.trans (Iff.trans ?_ Internal.mem_placedPiece.symm)
  refine forall_congr' fun i => and_congr ?_ ?_
  · constructor
    · intro H hi
      refine mem_of_eq (H (by omega)) ?_
      rw [show h = -(i : ℤ) by omega]
      ring
    · intro H hi
      refine mem_of_eq (H (by omega)) ?_
      rw [hi]
      ring
  · constructor <;> exact fun H hi => H (by omega)

theorem isBimoduleMap_backward :
    IsBimoduleMap (positiveCrossing k 1 1) (positiveCrossing k 1 1) 2 (-1) (backward k) :=
  ⟨(negativeCrossing k 1 1).d_xl_apply, (negativeCrossing k 1 1).d_xr_apply, fun a b m hm => by
    have h := (negativeCrossing k 1 1).d_mem _ _ _ ((positive_piece_eq a b m).mp hm)
    rw [show a + 2 * b = a + 2 + 2 * (b + -1) by ring, show -b + 1 = -(b + -1) by ring] at h
    exact (positive_piece_eq _ _ _).mpr h⟩

variable (k) in
/-- The differential of the positive crossing as a map of the negative one. -/
def forward : (negativeCrossing k 1 1).carrier →ₗ[k] (negativeCrossing k 1 1).carrier :=
  positiveD k 1 1

theorem isBimoduleMap_forward :
    IsBimoduleMap (negativeCrossing k 1 1) (negativeCrossing k 1 1) 2 (-1) (forward k) :=
  ⟨(positiveCrossing k 1 1).d_xl_apply, (positiveCrossing k 1 1).d_xr_apply, fun a b m hm => by
    have h := (positiveCrossing k 1 1).d_mem (a + 2 * b) (-b) m ((positive_piece_eq _ _ m).mpr (by
      rwa [neg_neg, show a + 2 * b + 2 * -b = a by ring]))
    have h' := (positive_piece_eq _ _ _).mp h
    rwa [show a + 2 * b + 2 * (-b + 1) = a + 2 by ring, show -(-b + 1) = b + -1 by ring] at h'⟩

variable (k) in
/-- The complex of a crossing of colours one of either sign. -/
abbrev unitCrossing (e : Bool) : GradedBimoduleComplex k (pairWeight 1 1) (pairWeight 1 1) :=
  if e then positiveCrossing k 1 1 else negativeCrossing k 1 1

theorem areHomotopic_unitCrossing (e : Bool) :
    AreHomotopic (unitCrossing k e) ((unitCrossing k e).xl (.inl 0))
        ((unitCrossing k e).xr (.inr 0)) ∧
      AreHomotopic (unitCrossing k e) ((unitCrossing k e).xl (.inr 0))
        ((unitCrossing k e).xr (.inl 0)) := by
  have key : ∀ {M : GradedBimoduleComplex k (pairWeight 1 1) (pairWeight 1 1)}
      {h : M.carrier →ₗ[k] M.carrier}, IsBimoduleMap M M 2 (-1) h →
      (∀ m, M.xl (.inl 0) m + M.xl (.inr 0) m = M.xr (.inl 0) m + M.xr (.inr 0) m) →
      (∀ m, M.d (h m) + h (M.d m) = M.xl (.inr 0) m - M.xr (.inl 0) m) →
      AreHomotopic M (M.xl (.inl 0)) (M.xr (.inr 0)) ∧
        AreHomotopic M (M.xl (.inr 0)) (M.xr (.inl 0)) := fun {M h} hh h₁ h₂ => by
    refine ⟨⟨-h, isBimoduleMap_neg hh, LinearMap.ext fun m => ?_⟩,
      ⟨h, hh, LinearMap.ext fun m => (h₂ m).symm⟩⟩
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.neg_apply, map_neg]
    rw [← neg_add, h₂, neg_sub, sub_eq_sub_iff_add_eq_add, h₁, add_comm]
  cases e with
  | true => exact key isBimoduleMap_backward crossingMul_leftValue_add d_backward
  | false =>
    exact key isBimoduleMap_forward crossingMul_leftValue_add fun m =>
      (add_comm _ _).trans (d_backward m)

theorem areHomotopic_extend {ι κ σ : Type} {wl : ι → ℤ} {wr : κ → ℤ}
    {C : GradedBimoduleComplex k wl wr} {i : ι} {j : κ} (h : AreHomotopic C (C.xl i) (C.xr j))
    (ws : σ → ℤ) :
    AreHomotopic (C.extendScalars ws) ((C.extendScalars ws).xl (.inl i))
      ((C.extendScalars ws).xr (.inl j)) := by
  obtain ⟨h, hh, he⟩ := h
  refine ⟨TensorProduct.map h LinearMap.id, isBimoduleMap_of (hh.isBimodHom.extendScalars ws),
    TensorProduct.ext' fun m p => ?_⟩
  have := congrArg (fun t : C.carrier => t ⊗ₜ[k] p) (LinearMap.congr_fun he m)
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    TensorProduct.sub_tmul, TensorProduct.add_tmul] at this
  exact this

end Soergel.BraidComplexSanity
