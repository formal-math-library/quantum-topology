import Canon.Other.Proofs.StableHomotopy.SphereFamily
import Canon.Other.Proofs.Lemmas.StableHomotopy.MilnorConstruction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The base of the universal family of spheres

Frames in enough coordinates form a path connected space, and Milnor's space is contractible, so the
base `(EK × frames) / H` of the universal family of spheres is path connected. The source of the
family is formed from the product of this base with the compactified coordinates.
-/

noncomputable section
namespace Canon
namespace StableHomotopy
open scoped unitInterval
open Real Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

namespace Frame

/-- Two frames with orthogonal spans are joined by turning one into the other. -/
theorem joined_of_orthogonal (f g : Frame ι q) (h : ∀ i j, ∑ k, f.1 i k * g.1 j k = 0) :
    Joined f g := by
  have hg : ∀ i j, ∑ k, g.1 i k * f.1 j k = 0 := fun i j =>
    (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans (h j i)
  let a : I → ℝ := fun t => t * (π / 2)
  let p : I → Frame ι q := fun t =>
    ⟨fun i => Real.cos (a t) • f.1 i + Real.sin (a t) • g.1 i, fun i j => by
      have hs := Real.sin_sq_add_cos_sq (a t)
      calc ∑ k, (Real.cos (a t) • f.1 i + Real.sin (a t) • g.1 i) k *
            (Real.cos (a t) • f.1 j + Real.sin (a t) • g.1 j) k
          = Real.cos (a t) ^ 2 * ∑ k, f.1 i k * f.1 j k +
            Real.sin (a t) ^ 2 * ∑ k, g.1 i k * g.1 j k +
            Real.cos (a t) * Real.sin (a t) * ∑ k, f.1 i k * g.1 j k +
            Real.cos (a t) * Real.sin (a t) * ∑ k, g.1 i k * f.1 j k := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
        _ = if i = j then 1 else 0 := by
            rw [f.2 i j, g.2 i j, h, hg]
            split_ifs <;> simp⟩
  refine ⟨⟨⟨p, Continuous.subtype_mk (continuous_pi fun i => ?_) _⟩, ?_, ?_⟩⟩
  · exact ((Real.continuous_cos.comp (continuous_subtype_val.mul continuous_const)).smul
      continuous_const).add ((Real.continuous_sin.comp
        (continuous_subtype_val.mul continuous_const)).smul continuous_const)
  · exact Subtype.ext (funext fun i => by simp [p, a])
  · exact Subtype.ext (funext fun i => by simp [p, a])

/-- A frame orthogonal to two given ones exists when there are enough coordinates. -/
theorem exists_orthogonal (hq : 2 * Fintype.card ι ≤ q) (f g : Frame ι q) :
    ∃ h : Frame ι q, (∀ i j, ∑ k, f.1 i k * h.1 j k = 0) ∧ ∀ i j, ∑ k, h.1 i k * g.1 j k = 0 := by
  classical
  let F : ι ⊕ ι → EuclideanSpace ℝ (ι ⊕ Fin q) :=
    Sum.elim (fun i => WithLp.toLp 2 (f.1 i)) fun i => WithLp.toLp 2 (g.1 i)
  let W := Submodule.span ℝ (Set.range F)
  have hW : Module.finrank ℝ W ≤ 2 * Fintype.card ι := by
    refine (finrank_range_le_card F).trans ?_
    simp [two_mul]
  have hd : Fintype.card ι ≤ Module.finrank ℝ Wᗮ := by
    have e := W.finrank_add_finrank_orthogonal
    simp only [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin] at e
    omega
  let b := stdOrthonormalBasis ℝ Wᗮ
  let s : ι ↪ Fin (Module.finrank ℝ Wᗮ) :=
    (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hd)
  have hb : ∀ x y : EuclideanSpace ℝ (ι ⊕ Fin q), inner ℝ x y = ∑ k, x k * y k := fun x y => by
    simp [PiLp.inner_apply, mul_comm]
  have hp : ∀ z j, ∑ k, F z k * (b (s j) : EuclideanSpace ℝ (ι ⊕ Fin q)) k = 0 := fun z j => by
    rw [← hb]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self z))
      (b (s j)).2
  refine ⟨⟨fun j k => (b (s j) : EuclideanSpace ℝ (ι ⊕ Fin q)) k, fun i j => ?_⟩,
    fun i j => hp (.inl i) j, fun i j => ?_⟩
  · rw [← hb, ← Submodule.coe_inner, orthonormal_iff_ite.1 b.orthonormal]
    simp [s.injective.eq_iff]
  · exact (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans (hp (.inr j) i)

/-- Frames in enough coordinates form a path connected space. -/
theorem pathConnectedSpace (hq : 2 * Fintype.card ι ≤ q) : PathConnectedSpace (Frame ι q) := by
  refine ⟨⟨standard ι q⟩, fun f g => ?_⟩
  obtain ⟨h, h₁, h₂⟩ := exists_orthogonal hq f g
  exact (joined_of_orthogonal f h h₁).trans (joined_of_orthogonal h g h₂)

end Frame

namespace ThomDatum.SphereFibration

variable {D : ThomDatum ι} (S : D.SphereFibration)

/-- Pairs of a point of `EK` and a frame in one orbit of the group. -/
def orbitSetoid (q : ℕ) : Setoid (UniversalSpace D.K × Frame ι q) where
  r a b := ∃ h ∈ S.group, (h • a.1, D.ρ h • a.2) = b
  iseqv :=
    { refl := fun a => ⟨1, one_mem _, by simp⟩
      symm := by
        rintro a b ⟨h, hh, rfl⟩
        exact ⟨h⁻¹, inv_mem hh, by simp [← mul_smul]⟩
      trans := by
        rintro a b c ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
        exact ⟨h * g, mul_mem hh hg, by simp [mul_smul]⟩ }

/-- The base `(EK × frames) / H` of the family of spheres is path connected in enough
coordinates. -/
theorem pathConnectedSpace_orbits (hq : 2 * Fintype.card ι ≤ q) :
    PathConnectedSpace (Quotient (S.orbitSetoid q)) := by
  have := UniversalSpace.contractibleSpace (G := D.K)
  have := Frame.pathConnectedSpace (ι := ι) hq
  infer_instance

/-- The class of a point of `EK` and a frame. -/
def orbitClass (a : UniversalSpace D.K × Frame ι q) : Quotient (S.orbitSetoid q) := Quotient.mk _ a

/-- The map to the orbits is an open quotient map. -/
theorem isOpenQuotientMap_orbitClass : IsOpenQuotientMap (S.orbitClass (q := q)) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU => ?_⟩
  refine isQuotientMap_quotient_mk'.isOpen_preimage.1 ?_
  change IsOpen (Quotient.mk (S.orbitSetoid q) ⁻¹' _)
  have e : Quotient.mk (S.orbitSetoid q) ⁻¹' (S.orbitClass '' U) = ⋃ h ∈ (S.group : Set D.K),
      (fun a : UniversalSpace D.K × Frame ι q => (h • a.1, D.ρ h • a.2)) ⁻¹' U := by
    ext a
    simp only [Set.mem_iUnion, Set.mem_preimage]
    refine ⟨?_, fun ⟨h, hh, ha⟩ =>
      ⟨(h • a.1, D.ρ h • a.2), ha, (Quotient.sound (s := S.orbitSetoid q) ⟨h, hh, rfl⟩).symm⟩⟩
    rintro ⟨b, hb, e⟩
    obtain ⟨h, hh, rfl⟩ := (S.orbitSetoid q).iseqv.symm (Quotient.exact e)
    exact ⟨h, hh, hb⟩
  rw [e]
  exact isOpen_biUnion fun h _ => hU.preimage
    (((continuous_const_smul h).comp continuous_fst).prodMk
      ((Frame.continuous_smul_const _).comp continuous_snd))

/-- A point of the family of spheres as an orbit and a vector. -/
def orbitPoint (a : D.SpherePoint q) :
    Quotient (S.orbitSetoid q) × OnePoint (Ambient ι q) := (S.orbitClass (a.1, a.2.1), a.2.2)

theorem isQuotientMap_orbitPoint : IsQuotientMap (S.orbitPoint (q := q)) :=
  ((S.isOpenQuotientMap_orbitClass.prodMap IsOpenQuotientMap.id).comp
    ((Homeomorph.prodAssoc _ _ _).symm.isOpenQuotientMap)).isQuotientMap

end ThomDatum.SphereFibration
end StableHomotopy
end Canon
