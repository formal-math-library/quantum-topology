import Canon.Other.Proofs.Lemmas.Skein.Stated.EndEdge
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.StackedEndHeights
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndHeights
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.SignedStateSum
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.TriangleEdges

/-!
# States with non-zero value in a triangle

An embedded diagram of arcs between different sides of an ideal triangle need not be a stack, so
a state with a bad arc can have a non-zero value. Reordering the heights into a stack replaces a
state only by states in which minus signs have moved towards the beginning of their sides. Hence
every state with non-zero value is dominated by one without a bad arc: with as many minus signs
on each side and at a larger weight, for any weight that decreases along the sides.

## Main results

* `Canon.Skein.StatedTangle.exists_mk_withEndHeights_swap_mixed`
* `Canon.IdealTriangulation.exists_dominating_state_of_value_ne_zero`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon

namespace Skein.StatedTangle

variable {S : MarkedSurface} {R : Type*} [CommRing R] {A : Rˣ}

/-- Exchanging the heights of two ends consecutive on a boundary edge gives a combination of the
classes with the new heights and the old signs or, when the end later on the edge has the sign
`-` and the other the sign `+`, the exchanged signs. -/
theorem exists_mk_withEndHeights_swap_mixed (α : StatedTangle S.punctured)
    (hT : α.toTangle.IsEmbeddedDiagram) {p q : α.End} {u : α.End → Ioo (0 : ℝ) 1}
    (hu : Injective fun e => (α.toTangle.endComponent e, u e))
    (hpq : α.toTangle.endComponent p = α.toTangle.endComponent q) (hlt : u p < u q)
    (hgap : ∀ e, α.toTangle.endComponent e = α.toTangle.endComponent p →
      ¬(u p < u e ∧ u e < u q)) (hu') :
    ∃ a b : R, StatedSkeinAlgebra.mk S.puncturedOrientation A
        ⟨hT.withEndHeights u hu, α.state⟩ =
      a • StatedSkeinAlgebra.mk S.puncturedOrientation A
          ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state⟩ +
        b • StatedSkeinAlgebra.mk S.puncturedOrientation A
          ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', α.state ∘ Equiv.swap p q⟩ ∧
      (b ≠ 0 →
        (α.state p = -1 ∧ α.state q = 1 ∧
            S.BoundaryPrecedes (α.endPoint q).proj.1.1 (α.endPoint p).proj.1.1) ∨
          (α.state p = 1 ∧ α.state q = -1 ∧
            S.BoundaryPrecedes (α.endPoint p).proj.1.1 (α.endPoint q).proj.1.1)) := by
  have := S.secondCountableTopology_carrier
  have : LocallyCompactSpace S.punctured := S.punctured.isOpen.locallyCompactSpace
  obtain ⟨ψ, v, w, hψ, hne, hxp, hxq⟩ := α.exists_chart_endPoints hT hpq hlt S.puncturedOrientation
  by_cases hs : α.state p = α.state q
  · obtain ⟨c, -, h⟩ := α.exists_mk_withEndHeights_swap_of_eq (R := R) (A := A)
      (o := S.puncturedOrientation) hT hu hpq hlt hgap hu' hs
    exact ⟨c, 0, by rw [h, zero_smul, add_zero], fun h => absurd rfl h⟩
  rcases hne.lt_or_gt with hvw | hvw
  · have h := mk_withEndHeights_exchange (R := R) (A := A) α hT hψ hxp hxq hvw hu hlt hgap hu'
    rcases Int.units_eq_one_or (α.state p) with hp | hp <;>
      rcases Int.units_eq_one_or (α.state q) with hq | hq
    · exact absurd (hp.trans hq.symm) hs
    · exact ⟨((A ^ 2 : Rˣ) : R), 0, by rw [h.2.1 hp hq, zero_smul, add_zero],
        fun h => absurd rfl h⟩
    · obtain ⟨b, hb⟩ := h.2.2.2 hp hq
      exact ⟨_, b, hb, fun _ => .inl ⟨hp, hq, by rw [hxp, hxq]; exact hψ.boundaryPrecedes hvw⟩⟩
    · exact absurd (hp.trans hq.symm) hs
  · have h := fun σ : α.End → ℤˣ => mk_withEndHeights_exchange (R := R) (A := A)
      (⟨α.toTangle, σ⟩ : StatedTangle S.punctured) hT hψ hxq hxp hvw hu'
      (by simpa using hlt) (α.gap_comp_swap hpq hgap) (α.injective_comp_swap_swap hu)
    have hback : ∀ σ : α.End → ℤˣ, StatedSkeinAlgebra.mk S.puncturedOrientation A
        ⟨hT.withEndHeights ((u ∘ Equiv.swap p q) ∘ Equiv.swap q p)
          (α.injective_comp_swap_swap hu), σ⟩ =
        StatedSkeinAlgebra.mk S.puncturedOrientation A ⟨hT.withEndHeights u hu, σ⟩ := fun σ => by
      congr 3
      funext e
      simp [Equiv.swap_comm q p]
    have hinv : ∀ σ : α.End → ℤˣ, σ q = 1 → σ p = -1 →
        StatedSkeinAlgebra.mk S.puncturedOrientation A ⟨hT.withEndHeights u hu, σ⟩ =
          (↑(A ^ 2)⁻¹ : R) • StatedSkeinAlgebra.mk S.puncturedOrientation A
            ⟨hT.withEndHeights (u ∘ Equiv.swap p q) hu', σ⟩ := fun σ h1 h2 => by
      rw [(h σ).2.1 h1 h2, hback, smul_smul, Units.inv_mul, one_smul]
    rcases Int.units_eq_one_or (α.state p) with hp | hp <;>
      rcases Int.units_eq_one_or (α.state q) with hq | hq
    · exact absurd (hp.trans hq.symm) hs
    · obtain ⟨b, hb⟩ := (h α.state).2.2.2 hq hp
      have h1 := hinv (α.state ∘ Equiv.swap q p) (by simp [hp]) (by simp [hq])
      have e : α.state ∘ Equiv.swap q p = α.state ∘ Equiv.swap p q := by rw [Equiv.swap_comm]
      dsimp only at hb
      rw [hback, hback, h1, smul_smul, e] at hb
      refine ⟨(↑(A ^ 2)⁻¹ : R), -(↑(A ^ 2)⁻¹ : R) * (b * (↑(A ^ 2)⁻¹ : R)), ?_,
        fun _ => .inr ⟨hp, hq, by rw [hxp, hxq]; exact hψ.boundaryPrecedes hvw⟩⟩
      rw [hb, smul_add, smul_smul, smul_smul, Units.inv_mul, one_smul, neg_mul, neg_smul,
        add_neg_cancel_right]
    · exact ⟨(↑(A ^ 2)⁻¹ : R), 0, by rw [hinv _ hq hp, zero_smul, add_zero], fun h => absurd rfl h⟩
    · exact absurd (hp.trans hq.symm) hs

end Skein.StatedTangle

namespace IdealTriangulation

open Skein BasedQuantumTorus MulOpposite

variable {P : MarkedSurface} {R : Type*} [CommRing R]

/-- A state with non-zero value of an embedded diagram in a triangle is dominated by a state
without a bad arc, for every weight decreasing along the sides. -/
theorem exists_dominating_state_of_value_ne_zero (hP : P.IsIdealTriangle)
    (T : IdealTriangulation P) (ω : Rˣ)
    (g : StatedSkeinAlgebra P.puncturedOrientation ω⁻¹ →ₐ[R]
      (T.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)
    (hg : T.HasCornerValues ω fun α =>
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)))
    (β : Tangle P.punctured) (hβ : β.IsEmbeddedDiagram) (hloop : β.numLoops = 0)
    (b : Fin β.numArcs → Bool)
    (hb : ∀ i, ∃ f n, T.side f (n + 1) = T.endEdge β (i, b i) ∧
      T.side f n = T.endEdge β (i, !b i))
    (w : β.End → ℤ)
    (hw : ∀ p q, T.endEdge β p = T.endEdge β q →
      P.BoundaryPrecedes (β.endPoint q).proj.1.1 (β.endPoint p).proj.1.1 → w p < w q)
    (s : β.End → ℤˣ)
    (h : unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ ⟨β, s⟩)) ≠ 0) :
    ∃ s' : β.End → ℤˣ, (∀ i, ¬(s' (i, b i) = -1 ∧ s' (i, !b i) = 1)) ∧ ∀ e,
      (Finset.univ.filter fun p => T.endEdge β p = e ∧ s' p = -1).card =
        (Finset.univ.filter fun p => T.endEdge β p = e ∧ s p = -1).card ∧
      ∑ p ∈ Finset.univ.filter (fun p => T.endEdge β p = e ∧ s p = -1), w p ≤
        ∑ p ∈ Finset.univ.filter (fun p => T.endEdge β p = e ∧ s' p = -1), w p ∧
      (∑ p ∈ Finset.univ.filter (fun p => T.endEdge β p = e ∧ s p = -1), w p =
          ∑ p ∈ Finset.univ.filter (fun p => T.endEdge β p = e ∧ s' p = -1), w p →
        ∀ p, T.endEdge β p = e → s p = s' p) := by
  classical
  obtain ⟨-, hside⟩ := hP.numFaces_eq_one_and_side_injective T
  let mk := StatedSkeinAlgebra.mk (R := R) P.puncturedOrientation ω⁻¹
  have hcomp : ∀ p q, β.endComponent p = β.endComponent q → T.endEdge β p = T.endEdge β q :=
    fun p q h => ((T.endEdge_eq_iff).2 (T.mem_edge_of_sameBoundaryEdge
      ((β.sameBoundaryEdge_iff_endComponent_eq p q).2 h) (T.endOnEdge_endEdge β p))).symm
  have hne : ∀ i, T.endEdge β (i, false) ≠ T.endEdge β (i, true) := fun i e => by
    obtain ⟨f, n, h₁, h₂⟩ := hb i
    have hbe : T.endEdge β (i, b i) = T.endEdge β (i, !b i) := by
      cases b i
      exacts [e, e.symm]
    have := hside f (h₁.trans (hbe.trans h₂.symm))
    revert this
    generalize n = m
    revert m
    decide
  obtain ⟨v, hv, hbelow⟩ := hβ.exists_stacked_endHeights fun i h => hne i (hcomp _ _ h)
  -- `Dom s s'`: as many minus signs on each side, with strictly greater weight unless equal
  let minus : Fin T.numEdges → (β.End → ℤˣ) → Finset β.End := fun e t =>
    Finset.univ.filter fun p => T.endEdge β p = e ∧ t p = -1
  let Dom : (β.End → ℤˣ) → (β.End → ℤˣ) → Prop := fun t t' => ∀ e,
    (minus e t').card = (minus e t).card ∧ ∑ p ∈ minus e t, w p ≤ ∑ p ∈ minus e t', w p ∧
      (∑ p ∈ minus e t, w p = ∑ p ∈ minus e t', w p → ∀ p, T.endEdge β p = e → t p = t' p)
  have hrefl : ∀ t, Dom t t := fun t e => ⟨rfl, le_rfl, fun _ _ _ => rfl⟩
  have htr : ∀ {t t' t''}, Dom t t' → Dom t' t'' → Dom t t'' := fun {t t' t''} h₁ h₂ e =>
    ⟨(h₂ e).1.trans (h₁ e).1, (h₁ e).2.1.trans (h₂ e).2.1, fun he p hp =>
      ((h₁ e).2.2 (le_antisymm (h₁ e).2.1 (he ▸ (h₂ e).2.1)) p hp).trans
        ((h₂ e).2.2 (le_antisymm (h₂ e).2.1 (he.symm ▸ (h₁ e).2.1)) p hp)⟩
  have hmove : ∀ t (m l : β.End), T.endEdge β m = T.endEdge β l → t m = -1 → t l = 1 →
      w m < w l → Dom t (t ∘ Equiv.swap m l) := by
    intro t m l hml hm hl hlt e
    by_cases he : T.endEdge β m = e
    · have hset : minus e (t ∘ Equiv.swap m l) = insert l ((minus e t).erase m) := by
        ext p
        rcases eq_or_ne p m with rfl | hpm
        · have : p ≠ l := fun h => by rw [h] at hlt; exact hlt.false
          simp [minus, hl, this]
        rcases eq_or_ne p l with rfl | hpl
        · simp [minus, hm, ← he, hml]
        · simp [minus, hpm, hpl, Equiv.swap_apply_of_ne_of_ne hpm hpl]
      have hmem : m ∈ minus e t := by simp [minus, he, hm]
      have hnmem : l ∉ (minus e t).erase m := by simp [minus, hl]
      have hsum : ∑ p ∈ minus e t, w p < ∑ p ∈ minus e (t ∘ Equiv.swap m l), w p := by
        rw [hset, Finset.sum_insert hnmem, ← Finset.add_sum_erase _ _ hmem]
        linarith
      refine ⟨?_, hsum.le, fun h => absurd h hsum.ne⟩
      rw [hset, Finset.card_insert_of_notMem hnmem, Finset.card_erase_add_one hmem]
    · have hsame : ∀ p, T.endEdge β p = e → t p = (t ∘ Equiv.swap m l) p := fun p hp => by
        rw [comp_apply, Equiv.swap_apply_of_ne_of_ne (fun h => he (by rw [← h]; exact hp))
          fun h => he (hml.trans (by rw [← h]; exact hp))]
      have hset : minus e (t ∘ Equiv.swap m l) = minus e t :=
        Finset.filter_congr fun p _ => and_congr_right fun hp => by rw [hsame p hp]
      exact ⟨by rw [hset], by rw [hset], fun _ => hsame⟩
  -- the class is a combination of classes of the stack with dominating states
  have hspan : mk ⟨β, s⟩ ∈
      Submodule.span R ((fun t => mk ⟨hβ.withEndHeights v hv, t⟩) '' {t | Dom s t}) := by
    have hown := Tangle.injective_endComponent_height (T := β)
    rw [show mk ⟨β, s⟩ = _ from StatedSkeinAlgebra.mk_congr
      (StatedTangle.isIsotopic_withEndHeights ⟨β, s⟩ hβ hown fun p q _ => Iff.rfl)]
    obtain ⟨_, hrel⟩ := rel_of_forall_exchange β.endComponent
      (r := fun u u' : β.End → Ioo (0 : ℝ) 1 => ∀ hu, ∃ hu', ∀ t,
        mk ⟨hβ.withEndHeights u hu, t⟩ ∈
          Submodule.span R ((fun t' => mk ⟨hβ.withEndHeights u' hu', t'⟩) '' {t' | Dom t t'}))
      (fun h₁ h₂ hu => by
        obtain ⟨hu', h₁⟩ := h₁ hu
        obtain ⟨hu'', h₂⟩ := h₂ hu'
        refine ⟨hu'', fun t => Submodule.span_le.2 ?_ (h₁ t)⟩
        rintro _ ⟨t', ht', rfl⟩
        exact Submodule.span_mono (image_mono fun t'' ht'' => htr ht' ht'') (h₂ t'))
      hown hv
      (fun u _ hsame hu => ⟨hv, fun t => Submodule.subset_span ⟨t, hrefl t,
        (StatedSkeinAlgebra.mk_congr (StatedTangle.isIsotopic_withEndHeights
          ⟨hβ.withEndHeights u hu, t⟩ (hβ.isEmbeddedDiagram_withEndHeights hu) (u := v) hv
          fun p q hc => by
            have hp := congrArg Prod.snd (hβ.proj_endPoint_withEndHeights hu p)
            have hq := congrArg Prod.snd (hβ.proj_endPoint_withEndHeights hu q)
            simp only at hp hq
            exact (show (_ : ℝ) < _ ↔ (u p : ℝ) < (u q : ℝ) by
              rw [← hp, ← hq]; rfl).trans (hsame p q hc))).symm⟩⟩)
      (fun u _ p q hc hlt hgap _ _ hu => by
        have hσ : ∀ e, β.endComponent (Equiv.swap p q e) = β.endComponent e := fun e => by
          rcases eq_or_ne e p with rfl | h1
          · rw [Equiv.swap_apply_left, hc]
          rcases eq_or_ne e q with rfl | h2
          · rw [Equiv.swap_apply_right, hc]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        refine ⟨fun a b h => (Equiv.swap p q).injective (hu (by simpa [hσ] using h)), fun t => ?_⟩
        obtain ⟨a, c, e, hdir⟩ := StatedTangle.exists_mk_withEndHeights_swap_mixed (R := R)
          (A := ω⁻¹) ⟨β, t⟩ hβ hu hc hlt hgap
          fun a b h => (Equiv.swap p q).injective (hu (by simpa [hσ] using h))
        rw [show mk ⟨hβ.withEndHeights u hu, t⟩ = _ from e]
        refine Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, hrefl t, rfl⟩)) ?_
        rcases eq_or_ne c 0 with rfl | hc0
        · rw [zero_smul]
          exact Submodule.zero_mem _
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
        rcases hdir hc0 with ⟨hp, hq, hpr⟩ | ⟨hp, hq, hpr⟩
        · exact hmove t p q (hcomp p q hc) hp hq (hw p q (hcomp p q hc) hpr)
        · rw [show (StatedTangle.state ⟨β, t⟩ ∘ Equiv.swap p q) = t ∘ Equiv.swap q p by
            rw [Equiv.swap_comm]]
          exact hmove t q p (hcomp q p hc.symm) hq hp (hw q p (hcomp q p hc.symm) hpr))
      hown
    exact hrel s
  by_contra hno
  push Not at hno
  refine h (?_ : unop (g (mk ⟨β, s⟩)) = 0)
  refine Submodule.span_induction (p := fun x _ => unop (g x) = 0) ?_ (by simp)
    (fun x y _ _ hx hy => by simp [hx, hy]) (fun c x _ hx => by simp [hx]) hspan
  rintro _ ⟨t, ht, rfl⟩
  have hbad : ∃ i, t (i, b i) = -1 ∧ t (i, !b i) = 1 := by
    by_contra hgood
    push Not at hgood
    obtain ⟨e, he⟩ := hno t hgood
    obtain ⟨h1, h2, h3⟩ := ht e
    obtain ⟨p, hp, hpne⟩ := (he h1 h2).2
    exact hpne (h3 (he h1 h2).1 p hp)
  obtain ⟨z, hz⟩ := exists_value_eq_zpow_smul_monomial hP T ω g hg
    ⟨hβ.withEndHeights v hv, t⟩ hloop
    (fun i a ha c hc e => (hβ.2.2.2.2 i i a ha c hc e).2)
    (hβ.isEmbeddedDiagram_withEndHeights hv).2.1 (T.endEdge β) (T.endOnEdge_endEdge β) b hb
    (fun i => (i : ℤ)) (fun i j h => Fin.ext (by simpa using h))
    fun i j hij => hbelow i j (by simpa using hij)
  obtain ⟨i, hi⟩ := hbad
  have hzero : (∏ i, if t (i, b i) = -1 ∧ t (i, !b i) = 1 then (0 : R) else 1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi)
  refine hz.trans ?_
  dsimp only
  rw [hzero, mul_zero, zero_smul]

end IdealTriangulation

end Canon

end
