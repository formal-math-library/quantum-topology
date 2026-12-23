import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.NormalMulticurves.Position
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.NormalMulticurves.SlabFamily
import Canon.Other.Proofs.Lemmas.Skein.StatedClosed.Equiv
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.VerticalPoint
import Canon.Other.Proofs.Skein.Stated.Simple
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Vertical tangles over links transverse to a triangulation

A link transverse to a triangulation may be given vertical framing and new heights, different at
all the crossings with the edges. This changes its class by a power of `-A³` only.

## Main results

* `Canon.IdealTriangulation.IsTransverseToEdges.exists_verticalTangle`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open Skein

/-- Countably many times in the unit interval are separated by a shifted sine. -/
lemma exists_shift_injOn_sin {P : Set ℝ} (hP : P.Countable) (hI : P ⊆ Ico 0 1) :
    ∃ c : ℝ, InjOn (fun t => Real.sin (2 * Real.pi * (t + c))) P := by
  have hbad : (⋃ p ∈ P, ⋃ q ∈ P, range fun k : ℤ => ((2 * k + 1 : ℝ) / 2 - p - q) / 2).Countable :=
    hP.biUnion fun p _ => hP.biUnion fun q _ => countable_range _
  obtain ⟨c, hc⟩ := (Set.Countable.dense_compl ℝ hbad).nonempty
  refine ⟨c, fun p hp q hq h => ?_⟩
  obtain ⟨k, h | h⟩ := Real.sin_eq_sin_iff.1 h
  · have hk : q - p = (k : ℝ) := by
      have : 2 * Real.pi * (q - p - k) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' (by positivity)
      · linarith
    obtain rfl : k = 0 := by
      have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [(hI hp).1, (hI hq).2]
      have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [(hI hp).2, (hI hq).1]
      have := Int.cast_lt.1 h1
      have := Int.cast_lt.1 h2
      omega
    simp only [Int.cast_zero, sub_eq_zero] at hk
    exact hk.symm
  · refine absurd (mem_biUnion hp (mem_biUnion hq (mem_range.2 ⟨k, ?_⟩))) hc
    have : Real.pi * (2 * (q + c) + 2 * (p + c) - (2 * k + 1)) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' Real.pi_ne_zero
    · show ((2 * k + 1 : ℝ) / 2 - p - q) / 2 = c
      linarith

namespace IdealTriangulation.IsTransverseToEdges

variable {S : MarkedSurface} {T : IdealTriangulation S}
  {L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S.punctured × openUnitInterval)}
  (h : T.IsTransverseToEdges L)
include h

/-- The projections of the components to the punctured surface are immersed. -/
lemma curveVelocity_fst_ne_zero (i : Fin L.numComponents) (t : ℝ) :
    curveVelocity (𝓡∂ 2) (fun u => (L.curve i u).1) t ≠ 0 :=
  IdealTriangulation.curveVelocity_fst_ne_zero (h.immersed i t)

/-- A transverse link has, up to a power of `-A³`, the class of a tangle of vertically framed loops
over its projection, whose heights differ at different crossings with the edges. -/
theorem exists_verticalTangle :
    ∃ α : Tangle S.punctured, α.numArcs = 0 ∧ α.IsEmbeddedDiagram ∧
      (∃ e : Fin α.numLoops ≃ Fin L.numComponents, ∀ i t,
        ((α.loop i t).proj.1 : S.carrier) = surfaceCurve L (e i) t) ∧
      (∀ i j s t, ((α.loop i s).proj.1 : S.carrier) ∈ T.skeleton →
        ((α.loop j t).proj.1 : S.carrier) ∈ T.skeleton →
        (α.loop i s).height = (α.loop j t).height → i = j ∧ ∃ k : ℤ, t = s + k) ∧
      ∀ (R : Type) [CommRing R] (A : Rˣ),
        IsFramingMultiple (thickeningOrientation S.puncturedOrientation) R A
          (SkeinAlgebra.mk S.puncturedOrientation R A L)
          (SkeinAlgebra.mk S.puncturedOrientation R A α.loopsLink) := by
  classical
  set n := L.numComponents
  have hfin : ∀ i, (Ico (0 : ℝ) 1 ∩ surfaceCurve L i ⁻¹' T.skeleton).Countable := fun i =>
    ((h.finite_times i 0 1).subset (inter_subset_inter_left _ Ico_subset_Icc_self)).countable
  choose c hc using fun i => exists_shift_injOn_sin (hfin i) inter_subset_left
  let H : Fin n → ℝ → ℝ := fun i t =>
    ((i : ℝ) + 1 / 2 + Real.sin (2 * Real.pi * (t + c i)) / 4) / n
  have hpos : ∀ i : Fin n, (0 : ℝ) < n := fun i => by
    exact_mod_cast Fin.pos i
  have hband : ∀ (i : Fin n) (t : ℝ),
      (i : ℝ) + 1 / 4 ≤ (i : ℝ) + 1 / 2 + Real.sin (2 * Real.pi * (t + c i)) / 4 ∧
      (i : ℝ) + 1 / 2 + Real.sin (2 * Real.pi * (t + c i)) / 4 ≤ (i : ℝ) + 3 / 4 := fun i t =>
    ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * (t + c i))],
      by linarith [Real.sin_le_one (2 * Real.pi * (t + c i))]⟩
  have hmem : ∀ i t, H i t ∈ Ioo (0 : ℝ) 1 := fun i t => by
    obtain ⟨h1, h2⟩ := hband i t
    have hn : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    refine ⟨div_pos ?_ (hpos i), (div_lt_one (hpos i)).2 ?_⟩ <;>
      linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  have hHs : ∀ i, ContDiff ℝ ∞ (H i) := fun i =>
    (contDiff_const.add ((Real.contDiff_sin.comp
      (contDiff_const.mul (contDiff_id.add contDiff_const))).div_const 4)).div_const _
  have hHp : ∀ i, Periodic (H i) 1 := fun i t => by
    simp only [H]
    rw [show 2 * Real.pi * (t + 1 + c i) = 2 * Real.pi * (t + c i) + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  let x : Fin n → ℝ → S.punctured := fun i t => (L.curve i t).1
  have hxs : ∀ i, ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ (x i) := fun i =>
    contMDiff_fst.comp (FramedLink.contMDiff_curve L i)
  have hxp : ∀ i, Periodic (x i) 1 := fun i t =>
    congrArg (fun z : S.punctured × openUnitInterval => z.1) (FramedLink.periodic_curve L i t)
  have hinj : ∀ i j s t, x i s = x j t → i = j ∧ ∃ k : ℤ, t = s + k := fun i j s t e =>
    h.embedded i j s t (congrArg Subtype.val e)
  let band : Fin n → ℝ → FramedPoint S.punctured := fun i t => vertPoint (x i t) (H i t) 1
  have hb : IsFramedLinkBand band :=
    { smooth := fun i => contMDiff_vertPoint (hxs i) (hHs i).contMDiff contMDiff_const
      periodic := fun i t => by simp only [band, hxp i t, hHp i t]
      injective := fun i j s t e =>
        hinj i j s t (congrArg (fun z : S.punctured × ℝ => z.1) e :)
      independent := fun i t => by
        refine linearIndependent_vertical (fun h0 => h.curveVelocity_fst_ne_zero i t ?_)
          one_ne_zero
        exact (curveVelocity_prodMk_fst ((hxs i t).mdifferentiableAt (by simp))
          (((hHs i).contMDiff t).mdifferentiableAt (by simp))).symm.trans h0 }
  let α : Tangle S.punctured := ⟨n, 0, band, fun i => i.elim0,
    { loops := hb
      smooth := fun i => i.elim0
      injective := fun i => i.elim0
      disjoint := fun i j => j.elim0
      loop_height := hmem
      arc_height := fun i => i.elim0
      loop_interior := fun i t =>
        ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (h.mem_interior i t)
      arc_interior := fun i => i.elim0
      end_boundary := fun i => i.elim0
      transverse := fun i => i.elim0
      independent := fun i => i.elim0
      vertical := fun i => i.elim0
      heights_ne := fun p => p.1.elim0 }⟩
  refine ⟨α, rfl, ⟨fun i t => ⟨1, one_pos, rfl⟩, fun i => i.elim0, hinj, fun i j => j.elim0,
    fun i => i.elim0⟩, ⟨Equiv.refl _, fun i t => rfl⟩, fun i j s t hs ht he => ?_,
    fun R _ A => ?_⟩
  · have he' : H i s = H j t := he
    have heq := (div_left_inj' (hpos i).ne').1 he'
    obtain rfl : i = j := by
      obtain ⟨a1, a2⟩ := hband i s
      obtain ⟨b1, b2⟩ := hband j t
      have h1 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) + 1 := by linarith
      have h2 : ((j : ℕ) : ℝ) < ((i : ℕ) : ℝ) + 1 := by linarith
      have h1' : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast h1
      have h2' : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast h2
      exact Fin.ext (by omega)
    refine ⟨rfl, ⌊t⌋ - ⌊s⌋, ?_⟩
    have hred : ∀ u, surfaceCurve L i u ∈ T.skeleton →
        Int.fract u ∈ Ico (0 : ℝ) 1 ∩ surfaceCurve L i ⁻¹' T.skeleton := fun u hu => by
      refine ⟨⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, ?_⟩
      have := (periodic_surfaceCurve (L := L) i).sub_int_mul_eq (x := u) ⌊u⌋
      rw [mul_one] at this
      show surfaceCurve L i (u - ⌊u⌋) ∈ T.skeleton
      rw [this]
      exact hu
    have hper : ∀ u : ℝ, Real.sin (2 * Real.pi * (Int.fract u + c i)) =
        Real.sin (2 * Real.pi * (u + c i)) := fun u => by
      rw [show 2 * Real.pi * (Int.fract u + c i) =
        2 * Real.pi * (u + c i) - (⌊u⌋ : ℝ) * (2 * Real.pi) by rw [Int.fract]; ring,
        Real.sin_sub_int_mul_two_pi]
    have := hc i (hred s hs) (hred t ht)
      (show Real.sin (2 * Real.pi * (Int.fract s + c i)) =
        Real.sin (2 * Real.pi * (Int.fract t + c i)) by rw [hper, hper]; linarith)
    simp only [Int.fract] at this
    push_cast
    linarith
  · refine mk_isFramingMultiple_of_slabFamily (g := fun i p => x i p.2) (h := H) (by simp)
      (Equiv.refl _) (Equiv.refl _) (fun i => (hxs i).comp contDiff_snd.contMDiff)
      (fun i s => hxp i) hHs hHp hmem (fun i t => rfl) h.curveVelocity_fst_ne_zero hinj
      (fun _ _ i t => .inl (h.curveVelocity_fst_ne_zero i t))
      (fun _ _ i j t u e _ => hinj i j t u e) fun i t => ?_
    exact ⟨rfl, Torus.coe_toHeight (hmem i t)⟩

end IdealTriangulation.IsTransverseToEdges

end Canon

end
