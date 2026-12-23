import Canon.Other.Proofs.Lemmas.LinearAlgebra.CommutingEigenvalues
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SideCurves
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceDimension

/-!
# A basis of a slice that the curves right of the chord separate

Given independent vectors for the coloured paths on which the curves over the chords and across
the holes act by the values of the colours, the paths through the first petal of colour `j / 2`
that leave it in `j` give a basis of the slice, and whatever commutes there with the curves right
of the chord is diagonal in it.

## Main results

* `Canon.BHMVPlanar.exists_slice_diagonalBasis`
-/

noncomputable section

open Finset Polynomial
open Canon.Skein.Encircling (loopEigen)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open StandardSurface QuantumRep HandlebodyProfile RegularFunction

/-- A coloured path through the first petal is fixed by its colours at the further holes. -/
theorem slicePath_ext {k m g j : ℕ} {x y : SlicePath k m g j}
    (ha : ∀ i, 0 < i → ∀ hi : i < g + 1, (x.1.1.1 ⟨i, hi⟩ : ℕ) = y.1.1.1 ⟨i, hi⟩)
    (hodd : ∀ i, 0 < i → ∀ hi : i < g + 1,
      (x.1.1.2 ⟨2 * i + 1, by omega⟩ : ℕ) = y.1.1.2 ⟨2 * i + 1, by omega⟩)
    (heven : ∀ i, 0 < i → ∀ hi : i < g + 1,
      (x.1.1.2 ⟨2 * i + 2, by omega⟩ : ℕ) = y.1.1.2 ⟨2 * i + 2, by omega⟩) : x = y := by
  obtain ⟨⟨⟨a, p⟩, hp⟩, ha₀, hp₂⟩ := x
  obtain ⟨⟨⟨b, q⟩, hq⟩, hb₀, hq₂⟩ := y
  simp only [TL.colourPaths, mem_filter, mem_univ, true_and] at hp hq
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun t => ?_)))
  · obtain ⟨i, hi⟩ := i
    rcases i with - | i
    · exact Fin.ext (ha₀.trans hb₀.symm)
    · exact Fin.ext (ha _ i.succ_pos hi)
  · obtain ⟨t, ht⟩ := t
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | rfl | h
    · exact Fin.ext (hp.1.trans hq.1.symm)
    · have h₁ := hp.2.2 ⟨0, by omega⟩
      have h₂ := hq.2.2 ⟨0, by omega⟩
      simp only [Fin.mk_zero', TL.truncatedCG] at h₁ h₂
      have e₁ : (p 0 : ℕ) = 0 := hp.1
      have e₂ : (q 0 : ℕ) = 0 := hq.1
      simp only [Nat.zero_div, Fin.mk_zero'] at h₁ h₂
      simp only at ha₀ hb₀
      refine Fin.ext ?_
      split_ifs at h₁ h₂ with c₁ c₂
      simp at c₁ c₂ ⊢
      omega
    · exact Fin.ext (hp₂.trans hq₂.symm)
    · refine Fin.ext ?_
      rcases Nat.even_or_odd' t with ⟨i, rfl | rfl⟩
      · obtain ⟨i, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
        exact heven i (by omega) (by omega)
      · exact hodd i (by omega) (by omega)

variable {g j r : ℕ} {A : ℂˣ}

/-- The paths of the slice give a basis of it in which whatever commutes with the curves right of
the chord is diagonal. -/
theorem exists_slice_diagonalBasis (hg : 0 < g) (hr : 3 ≤ r) (hA : IsPrimitiveRoot A (4 * r))
    (hj : Even j) (hjr : j ≤ r - 2)
    (e : ColouredPath (r - 2) (r - 1) (g + 1) → bhmvStateSpace ℂ A [g + 1])
    (hli : LinearIndependent ℂ e)
    (hchord : ∀ (k : ℕ) (hk : k < g + 1) x,
      bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
        (SkeinAlgebra.mk _ ℂ A (chordCurve (g + 1) hk).flatLift) (e x) =
          loopEigen A (x.1.2 ⟨2 * k + 2, by omega⟩ : ℕ) • e x)
    (hlow : ∀ (k : ℕ) (hk : k < g + 1) x,
      bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
        (SkeinAlgebra.mk _ ℂ A (arcCurve (g + 1) false hk).flatLift) (e x) =
          loopEigen A (x.1.2 ⟨2 * k + 1, by omega⟩ : ℕ) • e x)
    (harc : ∀ (k : ℕ) (hk : k < g + 1) x,
      bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
        (SkeinAlgebra.mk _ ℂ A (arcCurve (g + 1) true hk).flatLift) (e x) =
          loopEigen A (x.1.1 ⟨k, hk⟩ : ℕ) • e x) :
    ∃ b : Module.Basis (SlicePath (r - 2) (r - 1) g j) ℂ (petalSlice A g j),
      (∀ x, (b x : bhmvStateSpace ℂ A [g + 1]) = e x.1) ∧
      ∀ Z : Module.End ℂ (petalSlice A g j),
        (∀ (κ : SimpleClosedCurve (𝓡 2) (Surface (g + 1)))
          (_ : ∀ p ∈ κ.range, 9 / 2 < incl p 0)
          (hm : ∀ v ∈ petalSlice A g j, bhmvRepresentation ℂ A
            (StandardCollar.isBoundaryCollar (g + 1)) (SkeinAlgebra.mk _ ℂ A κ.flatLift) v ∈
              petalSlice A g j),
          Commute Z ((bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
            (SkeinAlgebra.mk _ ℂ A κ.flatLift)).restrict hm)) →
          ∀ x, ∃ z : ℂ, Z (b x) = z • b x := by
  have hfin := finite_bhmvStateSpace
    (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * r, by omega, hA.pow_eq_one⟩)
    (hA.pow_ne_one_of_pos_of_lt (by omega) (by omega)) [g + 1]
  let v : SlicePath (r - 2) (r - 1) g j → petalSlice A g j := fun x => ⟨e x.1, mem_petalSlice.2
    ⟨(hchord 0 g.succ_pos x.1).trans (congrArg (fun n => loopEigen A n • e x.1) x.2.2),
      (harc 0 g.succ_pos x.1).trans (congrArg (fun n => loopEigen A n • e x.1) x.2.1)⟩⟩
  have hv : LinearIndependent ℂ v := LinearIndependent.of_comp (petalSlice A g j).subtype
    (hli.comp _ Subtype.val_injective)
  have hdim := finrank_petalSlice hr hA hj hjr e hli (hchord 0 g.succ_pos) (harc 0 g.succ_pos)
  rw [← card_slicePath hj hjr (by omega)] at hdim
  refine ⟨Module.Basis.mk hv (hv.span_eq_top_of_card_eq_finrank' hdim.symm).ge,
    fun x => by simp [v], fun Z hZ => ?_⟩
  -- the curves of the further holes
  let κ : {k : ℕ // 0 < k ∧ k < g + 1} × Fin 3 → SimpleClosedCurve (𝓡 2) (Surface (g + 1)) :=
    fun kq => ![chordCurve (g + 1) kq.1.2.2, arcCurve (g + 1) false kq.1.2.2,
      arcCurve (g + 1) true kq.1.2.2] kq.2
  let n : {k : ℕ // 0 < k ∧ k < g + 1} × Fin 3 → SlicePath (r - 2) (r - 1) g j → ℕ := fun kq x =>
    ![(x.1.1.2 ⟨2 * kq.1.1 + 2, by have := kq.1.2.2; omega⟩ : ℕ),
      x.1.1.2 ⟨2 * kq.1.1 + 1, by have := kq.1.2.2; omega⟩,
      x.1.1.1 ⟨kq.1.1, kq.1.2.2⟩] kq.2
  have hκ : ∀ kq, ∀ p ∈ (κ kq).range, 9 / 2 < incl p 0 := by
    rintro ⟨⟨k, h0, hk⟩, q⟩
    fin_cases q
    exacts [lt_incl_chordCurve hk h0, lt_incl_arcCurve false hk h0, lt_incl_arcCurve true hk h0]
  have hm : ∀ kq, ∀ v ∈ petalSlice A g j, bhmvRepresentation ℂ A
      (StandardCollar.isBoundaryCollar (g + 1)) (SkeinAlgebra.mk _ ℂ A (κ kq).flatLift) v ∈
        petalSlice A g j := fun kq v hv => by
    simpa using aeval_flatLift_mem hg
      (fun y v hv => sideRepresentation_mem_petalSlice (j := j) hg y (v := v) hv) (hκ kq) X v hv
  refine Module.End.exists_smul_eq_of_commute _
    (fun kq => (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar (g + 1))
      (SkeinAlgebra.mk _ ℂ A (κ kq).flatLift)).restrict (hm kq))
    (fun kq x => loopEigen A (n kq x)) (fun kq x => Subtype.ext ?_) (fun x y h => ?_)
    (fun kq => hZ _ (hκ kq) (hm kq))
  · simp only [Module.Basis.mk_apply, LinearMap.coe_restrict_apply, SetLike.val_smul, v]
    obtain ⟨⟨k, h0, hk⟩, q⟩ := kq
    fin_cases q
    exacts [hchord k hk x.1, hlow k hk x.1, harc k hk x.1]
  · have hn : ∀ kq, n kq x = n kq y := fun kq => by
      have hlt : ∀ z, n kq z ∈ (Finset.range (r - 1) : Set ℕ) := fun z => by
        obtain ⟨⟨k, h0, hk⟩, q⟩ := kq
        simp only [coe_range, Set.mem_Iio]
        fin_cases q <;> simp [n] <;> omega
      exact Skein.injOn_loopEigen hA (hlt x) (hlt y) (h kq)
    exact slicePath_ext (fun i h0 hi => hn (⟨i, h0, hi⟩, 2)) (fun i h0 hi => hn (⟨i, h0, hi⟩, 1))
      fun i h0 hi => hn (⟨i, h0, hi⟩, 0)

end Canon.BHMVPlanar

end
