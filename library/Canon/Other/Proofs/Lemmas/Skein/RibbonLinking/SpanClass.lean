import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Transfer
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClosedBeside
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.StrandClass
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension

/-!
# The class of the degrees on the complement of a span

When weights of the colours balance modulo two at the coupons of a span and at one coupon below
and one above that close it up, they are the values on the meridians of a class on the open slab
off the span: the span is part of a closed graph beside a plane, onto whose side the slab retracts.

## Main results

* `Canon.EmbeddedRibbonGraph.bottomStrands_strandColour`
* `Canon.Skein.RibbonLevel.IsSpan.exists_class`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

section Labels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The colours of the strands at a coupon are those of its label. -/
theorem EmbeddedRibbonGraph.bottomStrands_strandColour (T : EmbeddedRibbonGraph κ Coupon I M)
    (c : Fin T.numCoupons) :
    T.bottomStrands T.strandColour c = (T.label c).bottom ∧
      T.topStrands T.strandColour c = (T.label c).top := by
  have key : ∀ p, T.strandEnd T.strandColour c p = (T.label c).portEnd p := fun p => by
    have h := (T.attached _ _ c p ((Prod.eta (T.endpoint.symm (.inl ⟨c, p⟩))).symm ▸
      T.endpoint.apply_symm_apply _)).1
    exact Prod.ext h rfl
  refine ⟨?_, ?_⟩
  · refine Eq.trans (congrArg List.ofFn (funext fun j => key (.inl j))) ?_
    exact List.ofFn_get _
  · refine Eq.trans (congrArg List.ofFn (funext fun j => key (.inr j))) ?_
    exact List.ofFn_get _

end Labels

namespace Skein.RibbonLevel

open RibbonExamples (Space)

variable {A : RibbonArrangement κ Coupon (𝓡 3) Space} {s t : List (TangleEnd κ)}
  {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ} {a b : ℝ}

/-- **Weights balanced modulo two at the coupons of a span, and at two that close it up, are the
meridian values of a class on the open slab off the span.** -/
theorem IsSpan.exists_class (hA : IsSpan A s t x x' a b) (hab : a < b)
    (hx : StrictMono x) (hxm : ∀ i, |x i| < 1) (hx' : StrictMono x') (hxm' : ∀ i, |x' i| < 1)
    (G : RibbonTangle.Tangle κ Coupon) (hG : RibbonPicture.ofGraph G = A.picture)
    {s' : List (TangleEnd κ)} (boxA : Coupon [] (s ++ s')) (boxB : Coupon (t ++ s') []) (g : κ → ℂ)
    (hbal : ∀ l : CouponLabel κ Coupon, (l = ⟨_, _, boxA⟩ ∨ l = ⟨_, _, boxB⟩ ∨
      ∃ q ∈ A.picture.coupons, q.2 = l) → ∃ n : ℤ,
        (l.top.map fun e => if e.2 then g e.1 else -g e.1).sum -
          (l.bottom.map fun e => if e.2 then g e.1 else -g e.1).sum = 2 * n) :
    ∃ θ : singularHomology 1 ↥(G.image ∪ {z | z 1 ∉ Ioo a b})ᶜ →+
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      ∀ (e : G.Strand) (D : Set ℝ) (μ : C(Circle, ↥(G.image ∪ {z | z 1 ∉ Ioo a b})ᶜ)),
        D ⊆ G.domain e →
        IsMeridianLoop (standardOrientation 3) (G.image ∪ {z | z 1 ∉ Ioo a b}) (G.curve e) D μ →
          θ (loopHomologyClass μ) = QuotientAddGroup.mk (g (G.strandColour e)) := by
  obtain ⟨W, α, hW, hAα, hmid, hlab⟩ := hA.exists_closed_beside hab hx hxm hx' hxm' boxA boxB
  obtain ⟨θ, hθ⟩ := RibbonLinking.exists_class_of_netFlow W hW (fun e => g (W.strandColour e))
    fun c => by
      obtain ⟨n, hn⟩ := hbal _ (hlab c)
      obtain ⟨hb, ht⟩ := W.bottomStrands_strandColour c
      exact ⟨n, by rw [W.netFlow_vertexAt_some W.strandColour g c, hb, ht, hn]⟩
  have hGimage : G.image = A.picture.points := by rw [← hG, RibbonPicture.points_ofGraph]
  have hWside : ∀ z : Space, z 1 ∈ Icc a b → z 0 < α → (z ∈ W.image ↔ z ∈ G.image) := by
    intro z h1 h0
    rw [hGimage, ← RibbonPicture.points_ofGraph, ← hmid]
    refine ⟨fun hz => ?_, fun hz => RibbonPicture.points_restrict_subset _ _ hz⟩
    exact mem_points_restrict (U := {z : Space | z 1 ∈ Icc a b ∧ z 0 < α}) hz ⟨h1, h0⟩
  set K := G.image ∪ {z : Space | z 1 ∉ Ioo a b}
  obtain ⟨α', hα', hAα'⟩ : ∃ α' < α, ∀ z ∈ G.image, z 0 ≤ α' := by
    rcases G.image.eq_empty_or_nonempty with he | hne
    · exact ⟨α - 1, by linarith, by simp [he]⟩
    obtain ⟨z, hz, hmax⟩ := G.isCompact_image.exists_isMaxOn hne
      (show Continuous fun z : Space => z 0 by fun_prop).continuousOn
    exact ⟨z 0, hAα z (hGimage ▸ hz), fun w hw => hmax hw⟩
  set β := (α' + α) / 2 with hβ
  let h : Space → Space := fun z => !₂[min (z 0) β, z 1, z 2]
  have hh : Continuous h := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop
  have hfix : ∀ z : Space, z 0 ≤ β → h z = z := fun z hz => by
    ext k; fin_cases k <;> simp [h, min_eq_left hz]
  have hmaps : ∀ z ∈ Kᶜ, h z ∈ W.imageᶜ := by
    intro z hz hm
    have h1 : z 1 ∈ Ioo a b := not_not.1 fun hn => hz (.inr hn)
    have h0 : h z 0 ≤ β := by simp [h]
    have hG' : h z ∈ G.image := (hWside _ (by simpa [h] using Ioo_subset_Icc_self h1)
      (h0.trans_lt (by linarith))).1 hm
    rcases le_or_gt (z 0) β with hle | hlt
    · rw [hfix z hle] at hG'
      exact hz (.inl hG')
    · have := hAα' _ hG'
      simp [h, min_eq_right hlt.le] at this
      linarith
  let f : C(↥Kᶜ, ↥W.imageᶜ) := ⟨fun z => ⟨h z, hmaps z z.2⟩,
    (hh.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨θ.comp (singularHomologyMap 1 f), fun e D μ hD hμ => ?_⟩
  obtain ⟨u, hu, hnear⟩ := hμ.exists_near
  set C : Set Space := {z | β ≤ z 0}
  have huG : G.curve e u ∈ G.image := .inl (mem_iUnion.2 ⟨e, u, hD hu, rfl⟩)
  obtain ⟨γ, ⟨φ, hl, hi, ho, haxis, ⟨σ, hσ, hσc, hσa⟩, hw⟩, hhom, -⟩ :=
    hnear C (isClosed_le continuous_const (by fun_prop)) fun hC => by
      have h1 := hAα' _ huG
      have h2 : β ≤ G.curve e u 0 := hC
      linarith
  have hsub : W.image ⊆ K ∪ C := fun z hz => by
    by_cases h1 : z 1 ∈ Ioo a b
    · rcases le_or_gt β (z 0) with hC | hC
      · exact .inr hC
      · exact .inl (.inl ((hWside z (Ioo_subset_Icc_self h1) (by linarith)).1 hz))
    · exact .inl (.inr h1)
  have hax : ∀ x, φ x ∈ W.image ↔ x 0 = 0 ∧ x 1 = 0 := fun x => by
    refine ⟨fun hm => (haxis x).1 (hsub hm), fun hx => ?_⟩
    have hz : x = !₂[0, 0, x 2] := by ext k; fin_cases k <;> simp [hx.1, hx.2]
    rw [hz, (hσa _).2]
    have hm : G.curve e (σ (x 2)) ∈ G.image :=
      .inl (mem_iUnion.2 ⟨e, _, hD (hσa _).1.1, rfl⟩)
    exact (hWside _ (hA.points_mem (hGimage ▸ hm)).2.1 (hAα _ (hGimage ▸ hm))).2 hm
  let γ' : C(Circle, ↥W.imageᶜ) :=
    (ContinuousMap.inclusion (compl_subset_compl.2 hsub)).comp γ
  have hcores : G.CoresLie W := fun e t ht => by
    have hd := (congrArg RibbonPicture.ribbons hmid).symm.subset
      ((congrArg RibbonPicture.ribbons hG).subset
        (show ((G.band e t, ⟨G.curve e t, (1 : ℝ) • G.velocity e t⟩, G.strandColour e) :
          RibbonPoint κ (𝓡 3) Space) ∈ (RibbonPicture.ofGraph G).ribbons from
            ⟨e, t, ht, 1, one_pos, rfl⟩))
    obtain ⟨⟨e', t', ht', r, hr, heq⟩, -⟩ := hd
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    refine ⟨e', t', ht', ?_, h3.symm, r, hr, ?_⟩
    · exact (congrArg (fun v : TangentBundle (𝓡 3) Space => v.proj) h1).symm
    · have := congrArg (fun v : TangentBundle (𝓡 3) Space => (v.2 : Space)) h2
      simpa using this
  obtain ⟨e', hcol, he'⟩ := IsMeridianLoop.exists_strand_covering (T := W) (G := G)
    (o := standardOrientation 3) (K := W.image) (e := e) (D := {u | u ∈ D ∧ G.curve e u ∉ C})
    (fun u hu => hD hu.1) (fun t ht => hcores e t (hD ht.1)) (γ := γ')
    ⟨φ, hl, hi, ho, hax, ⟨σ, hσ, hσc, hσa⟩, hw⟩
  have hval := hθ e' γ' he'
  rw [hcol] at hval
  rw [← hval]
  show θ (singularHomologyMap 1 f (loopHomologyClass μ)) = _
  rw [← loopHomologyClass_eq_of_homotopic hhom, singularHomologyMap_loopHomologyClass]
  refine congrArg θ (congrArg loopHomologyClass (ContinuousMap.ext fun w => Subtype.ext ?_))
  refine hfix _ (le_of_lt (not_le.1 fun hC => ?_))
  exact (γ w).2 (.inr hC)

end Skein.RibbonLevel

end Canon

end
