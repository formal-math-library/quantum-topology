import Canon.Other.Proofs.Lemmas.TQFT.Surface.Circle
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerGluing
import Canon.Other.Proofs.TQFT.Disc
import Mathlib.Analysis.Convex.Contractible

/-!
# Euler characteristics of clopen parts of surface bordisms

Clopen parts of closed one-manifolds and of cylinders have Euler characteristic zero, the disc
has one, and a clopen part of a composite has the sum of those of its two halves.

## Main results

* `hasEulerChar_gluing_clopen`, `hasEulerChar_comp_clopen`, `hasEulerChar_clopen`, `hasEulerChar_cylinder_clopen`,
  `hasEulerChar_disc`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TQFT

variable {X Y Z : ClosedOrientedManifold 1}

/-! ### One-manifolds, cylinders and discs -/

/-- Every clopen part of the circle has Euler characteristic zero. -/
theorem hasEulerChar_circle_clopen {S : Set Circle} (hS : IsClopen S) : HasEulerChar S 0 := by
  rcases isClopen_iff.1 hS with rfl | rfl
  · exact hasEulerChar_of_isEmpty
  · exact hasEulerChar_circle.of_homeomorph (Homeomorph.Set.univ Circle).symm

/-- Every clopen part of a closed one-manifold has Euler characteristic zero. -/
theorem hasEulerChar_clopen (X : ClosedOrientedManifold 1) {S : Set X.carrier} (hS : IsClopen S) :
    HasEulerChar S 0 := by
  obtain ⟨m, φ, -⟩ := exists_circlePower_diffeomorph X
  refine HasEulerChar.of_homeomorph ?_ (preimageHomeomorph φ.toHomeomorph S)
  suffices h : ∀ m (S : Set (circlePower m).manifold.carrier), IsClopen S → HasEulerChar S 0 from
    h m _ (hS.preimage φ.toHomeomorph.continuous)
  clear φ m
  intro m
  induction m with
  | zero =>
    intro S _
    have : IsEmpty (circlePower 0).manifold.carrier :=
      inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)
    exact hasEulerChar_of_isEmpty
  | succ m ih =>
    intro S hS
    exact ((ih _ (hS.preimage continuous_inl)).sum
      (hasEulerChar_circle_clopen (hS.preimage continuous_inr))).of_homeomorph (sumSetHomeomorph S)

/-- A clopen part of a cylinder has Euler characteristic zero. -/
theorem hasEulerChar_cylinder_clopen {S : Set (X.carrier × Icc (0 : ℝ) 1)} (hS : IsClopen S) :
    HasEulerChar S 0 := by
  let S₀ : Set X.carrier := (fun x ↦ (x, (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1))) ⁻¹' S
  have hS₀ : IsClopen S₀ := hS.preimage (by fun_prop)
  have hmem : ∀ p, p ∈ S ↔ p.1 ∈ S₀ := fun p ↦ by
    have h : IsPreconnected (range fun t : Icc (0 : ℝ) 1 ↦ (p.1, t)) :=
      isPreconnected_range (by fun_prop)
    exact ⟨fun hp ↦ h.subset_isClopen hS ⟨p, ⟨p.2, rfl⟩, hp⟩ ⟨_, rfl⟩,
      fun hp ↦ h.subset_isClopen hS ⟨_, ⟨_, rfl⟩, hp⟩ ⟨p.2, rfl⟩⟩
  let e : ↥S₀ × Icc (0 : ℝ) 1 ≃ₜ S :=
    { toFun := fun p ↦ ⟨(p.1.1, p.2), (hmem _).2 p.1.2⟩
      invFun := fun p ↦ (⟨p.1.1, (hmem _).1 p.2⟩, p.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc 0 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  exact ((hasEulerChar_clopen X hS₀).of_homotopyEquiv
    (((ContinuousMap.HomotopyEquiv.refl S₀).prodCongr
      (ContractibleSpace.hequiv (X := Icc (0 : ℝ) 1) (Y := Unit)).some).trans
        (Homeomorph.prodUnique S₀ Unit).toHomotopyEquiv).symm).of_homeomorph e

/-- The disc has Euler characteristic one. -/
theorem hasEulerChar_disc : HasEulerChar Canon.Manifold.CollaredDisc 1 := by
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  exact (hasEulerChar_of_contractible (X := Metric.closedBall (0 : ℂ) 1)).of_homeomorph
    ((Homeomorph.refl ℂ).subtype fun z ↦
        by simp : Metric.closedBall (0 : ℂ) 1 ≃ₜ {z : ℂ // ‖z‖ ≤ 1})

/-! ### Gluing -/

/-- In a gluing along a manifold whose clopen parts have Euler characteristic zero a clopen set has
the sum of the Euler characteristics of its two parts. -/
theorem hasEulerChar_gluing_clopen {M A B : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M] [TopologicalSpace A]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) A]
    [IsManifold (collarModel 1) ∞ A] [CompactSpace A] [TopologicalSpace B]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) B]
    [IsManifold (collarModel 1) ∞ B] [CompactSpace B]
    (G : Canon.Manifold.CollarGluing (𝓡 1) M A B) [T2Space G.Space]
    (hM : ∀ T : Set M, IsClopen T → HasEulerChar T 0) {S : Set G.Space} (hS : IsClopen S)
    {a b : ℤ} (ha : HasEulerChar ↥(G.inl ⁻¹' S) a) (hb : HasEulerChar ↥(G.inr ⁻¹' S) b) :
    HasEulerChar S (a + b) := by
  let eA : A ≃ₜ range G.inl :=
    (G.continuous_inl.isClosedEmbedding G.inl_injective).isEmbedding.toHomeomorph
  let eB : B ≃ₜ range G.inr :=
    (G.continuous_inr.isClosedEmbedding G.inr_injective).isEmbedding.toHomeomorph
  have hY : IsClopen {y : M | G.seam (y, 0) ∈ S} :=
    hS.preimage (G.continuous_seam.comp (continuous_id.prodMk continuous_const))
  rw [← sub_zero (a + b)]
  refine HasEulerChar.of_seam_clopen (A := range G.inl) (B := range G.inr) (e := G.seam)
    (G.continuous_inl.isClosedEmbedding G.inl_injective).isClosed_range
    (G.continuous_inr.isClosedEmbedding G.inr_injective).isClosed_range
    (eq_univ_of_forall G.exists_inl_or_inr) G.isOpenEmbedding_seam ?_ ?_ ?_ hS
    (ha.of_homeomorph (preimageHomeomorph eA (Subtype.val ⁻¹' S)))
    (hb.of_homeomorph (preimageHomeomorph eB (Subtype.val ⁻¹' S))) (hM _ hY)
  · exact fun p ↦ ⟨fun ⟨w, hw⟩ ↦ (G.seam_eq_inl hw.symm).1,
      fun hp ↦ ⟨_, (G.seam_of_nonpos hp).symm⟩⟩
  · exact fun p ↦ ⟨fun ⟨w, hw⟩ ↦ (G.seam_eq_inr hw.symm).1,
      fun hp ↦ ⟨_, (G.seam_of_nonneg hp).symm⟩⟩
  · rintro _ ⟨⟨w, rfl⟩, v, hv⟩
    obtain ⟨y, rfl, -⟩ := G.inl_eq_inr_iff.1 hv.symm
    exact ⟨(y, 0), (G.inl_collar₁ y 0).symm ▸ congrArg G.seam (by simp)⟩

/-- In a composite a clopen set has the sum of the Euler characteristics of its two parts. -/
theorem hasEulerChar_comp_clopen (W : Bordism X Y) (V : Bordism Y Z)
    {S : Set (W.gluing V).Space} (hS : IsClopen S) {a b : ℤ}
    (ha : HasEulerChar ↥((W.gluing V).inl ⁻¹' S) a)
    (hb : HasEulerChar ↥((W.gluing V).inr ⁻¹' S) b) : HasEulerChar S (a + b) :=
  have : T2Space (W.gluing V).Space := inferInstanceAs (T2Space (W.comp V).carrier)
  hasEulerChar_gluing_clopen _ (fun _ hT ↦ hasEulerChar_clopen Y hT) hS ha hb

end Canon.TQFT

end
