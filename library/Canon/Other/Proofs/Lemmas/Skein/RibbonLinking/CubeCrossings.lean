import Canon.Other.Proofs.Lemmas.Knot.Crossing.Value
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.DrawingCrossings

/-!
# The pairing inside a cube

Finitely many arcs lie in the points of a drawing, at each crossing one rising arc through the
lower and one through the upper point. Their lift, closed above, pairs with them, closed below, as
the crossings do: one fixed value for each, with the sign of the crossing and the multiplicities of
its two arcs.

## Main statements

* `Canon.Skein.RibbonLinking.eventually_crossPairing_eq`.
-/

noncomputable section

open Set Filter
open scoped Manifold Topology

namespace Canon.Skein.RibbonLinking

open ChainLinking

universe u v

/-- An arc that rises through a point, stays near it and is at its height only there. -/
structure IsArcThrough (x : V) (r : ℝ) (γ : ℝ → V) : Prop where
  ends : γ 0 1 < x 1 ∧ x 1 < γ 1 1
  near : ∀ s, dist (γ s) x < r
  unique : ∀ s, γ s 1 = x 1 → γ s = x

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon}

/-- For all small lifts the pairing of such arcs is the sum over the crossings. -/
theorem eventually_crossPairing_eq {c : ℝ}
    (hc : ∀ (o : Bool) (ε m : ℝ) (U O : ℝ → V), 0 < ε → IsCrossingPair o ε m U O →
      crossPairing ε (Finsupp.single U 1) (Finsupp.single O 1) = bif o then c else -c)
    (hbox : ∀ z ∈ P.points, |z 2| < 1) (S : Finset (CrossingPoint κ))
    (r : CrossingPoint κ → ℝ)
    (hS : ∀ k ∈ S, k.over.framed.proj 0 = k.under.framed.proj 0 ∧
      k.over.framed.proj 1 = k.under.framed.proj 1 ∧
      k.under.framed.proj 2 < k.over.framed.proj 2)
    (hsides : ∀ k ∈ S, ∀ p ∈ P.points, ∀ q ∈ P.points, dist p k.under.framed.proj < r k →
      dist q k.over.framed.proj < r k → p 1 = q 1 →
      (p 1 < k.under.framed.proj 1 → bif k.fromLeft then q 0 < p 0 else p 0 < q 0) ∧
      (k.under.framed.proj 1 < p 1 → bif k.fromLeft then p 0 < q 0 else q 0 < p 0))
    (hall : ∀ p ∈ P.points, ∀ q ∈ P.points, p 0 = q 0 → p 1 = q 1 → p 2 < q 2 →
      ∃ k ∈ S, p = k.under.framed.proj ∧ q = k.over.framed.proj)
    {ι : Type*} [Fintype ι] (m : ι → ℤ) (β : ι → ℝ → V)
    (hβ : ∀ i, IsSmooth (Finsupp.single (β i) (1 : ℤ))) (hP : ∀ i, range (β i) ⊆ P.points)
    (u o : S → ι) (hu : ∀ k : S, IsArcThrough k.1.under.framed.proj (r k) (β (u k)))
    (ho : ∀ k : S, IsArcThrough k.1.over.framed.proj (r k) (β (o k)))
    (honly : ∀ (k : S) (i : ι), (k.1.under.framed.proj ∈ range (β i) → i = u k) ∧
      (k.1.over.framed.proj ∈ range (β i) → i = o k))
    (hinj : Function.Injective u) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), crossPairing ε (family m β) (family m β) =
      c * ((∑ k : S, (bif k.1.fromLeft then 1 else -1) * (m (u k) * m (o k)) : ℤ) : ℝ) := by
  classical
  have hr : ∀ i, range (β i) ⊆ β i '' Icc 0 1 ∧ ContDiff ℝ 1 (β i) := fun i =>
    ⟨(hβ i (β i) (by simp)).2, (hβ i (β i) (by simp)).1⟩
  have hsmall : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, -1 < β i t 2 ∧ β i t 2 + ε < 1 := fun i => by
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, -1 < β i t 2 ∧ β i t 2 + ε < 1 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      have hc2 : Continuous fun z : ℝ × ℝ => β i z.2 2 :=
        ((contDiff_piLp 2).1 (hr i).2 2).continuous.comp continuous_snd
      have hb := abs_lt.1 (hbox _ (hP i (mem_range_self t)))
      exact ((hc2.continuousAt (x := ((0 : ℝ), t))).eventually_const_lt hb.1).and
        (((hc2.add continuous_fst).continuousAt (x := ((0 : ℝ), t))).eventually_lt_const
          (by simpa using hb.2))
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with ε hε t
    obtain ⟨t', ht', e⟩ := (hr i).1 (mem_range_self t)
    exact e ▸ hε t' ht'
  have hdepth : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ k ∈ S, k.under.framed.proj 2 + ε < k.over.framed.proj 2 := by
    refine (Filter.eventually_all_finset S).2 fun k hk => ?_
    filter_upwards [(eventually_lt_nhds (sub_pos.2 (hS k hk).2.2)).filter_mono
      nhdsWithin_le_nhds] with ε hε
    linarith
  filter_upwards [eventually_all.2 hsmall, hdepth, self_mem_nhdsWithin] with ε hsm hd hpos
  have hpair : ∀ i j, (i, j) ∉ Finset.univ.image (fun k : S => (u k, o k)) →
      crossPairing ε (Finsupp.single (β i) 1) (Finsupp.single (β j) 1) = 0 := fun i j hij => by
    have hpts : ∀ i, points (Finsupp.single (β i) (1 : ℤ)) = range (β i) := fun i => by
      simp [points]
    refine crossPairing_eq_zero_of_above (hβ i) (hβ j) ?_ ?_ ?_
    · rw [hpts]
      rintro _ ⟨t, rfl⟩
      exact ⟨by linarith [(hsm i t).1, show (0 : ℝ) < ε from hpos], (hsm i t).2.le⟩
    · rw [hpts]
      rintro _ ⟨t, rfl⟩
      exact ⟨(hsm j t).1.le, by linarith [(hsm j t).2, show (0 : ℝ) < ε from hpos]⟩
    · rw [hpts, hpts]
      intro p hp q hq e0 e1
      by_contra hle
      obtain ⟨k, hk, rfl, rfl⟩ := hall p (hP i hp) q (hP j hq) e0 e1
        (by linarith [show (0 : ℝ) < ε from hpos])
      exact hij (Finset.mem_image.2 ⟨⟨k, hk⟩, Finset.mem_univ _,
        by rw [(honly ⟨k, hk⟩ i).1 hp, (honly ⟨k, hk⟩ j).2 hq]⟩)
  have hval : ∀ k : S, crossPairing ε (Finsupp.single (β (u k)) 1)
      (Finsupp.single (β (o k)) 1) = bif k.1.fromLeft then c else -c := fun ⟨k, hk⟩ => by
    refine hc _ ε (k.under.framed.proj 1) _ _ hpos ⟨⟨(hr _).2, (hr _).2⟩, hsm _, hsm _,
      (hu ⟨k, hk⟩).ends, (hS k hk).2.1 ▸ (ho ⟨k, hk⟩).ends, fun s t e => ?_⟩
    obtain ⟨hlt, hgt⟩ := hsides k hk _ (hP _ (mem_range_self s)) _ (hP _ (mem_range_self t))
      ((hu ⟨k, hk⟩).near s) ((ho ⟨k, hk⟩).near t) e
    refine ⟨hlt, hgt, fun hm => ?_⟩
    rw [(hu ⟨k, hk⟩).unique s hm, (ho ⟨k, hk⟩).unique t (by rw [← e, hm, (hS k hk).2.1])]
    exact ⟨(hS k hk).1.symm, hd k hk⟩
  have hbil : crossPairing ε (family m β) (family m β) = ∑ z : ι × ι, (m z.1 * m z.2 : ℤ) •
      crossPairing ε (Finsupp.single (β z.1) 1) (Finsupp.single (β z.2) 1) := by
    have e : family m β = ∑ i, m i • Finsupp.single (β i) (1 : ℤ) := by simp [family]
    rw [e, Fintype.sum_prod_type]
    simp only [map_sum, map_zsmul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      Finset.smul_sum, smul_smul]
    exact Finset.sum_comm.trans
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (m j)])
  rw [hbil, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun k : S => (u k, o k)))
    fun z _ hz => by rw [hpair z.1 z.2 hz, smul_zero],
    Finset.sum_image fun k _ l _ e => hinj (congrArg Prod.fst e), Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hval k, zsmul_eq_mul]
  cases k.1.fromLeft <;> simp <;> ring

end Canon.Skein.RibbonLinking
