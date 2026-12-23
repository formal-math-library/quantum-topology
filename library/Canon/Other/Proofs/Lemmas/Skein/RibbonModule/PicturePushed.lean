import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CoverPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture

/-!
# Pictures pushed by maps

A picture in a set on which a map is injective with injective differentials is determined by its
image, maps with one germ along a picture give it one image, and a graph whose strands and coupons
a map carries exactly to those of another has its picture carried to that of the other.

## Main results

* `Canon.Skein.RibbonPicture.eq_of_map_eq`
* `Canon.Skein.RibbonPicture.map_map_of_eventuallyEq`
* `Canon.EmbeddedRibbonGraph.map_ofGraph_eq_of_strandsAlong_eq`, `ofGraph_eq_union_map`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

namespace Skein.RibbonPicture

/-- In a set on which a map is injective with injective differentials, a picture is determined by
its image. -/
lemma eq_of_map_eq {f : M → N} {V : Set M} (hinj : InjOn f V)
    (hd : ∀ z ∈ V, Injective (mfderiv I J f z)) {P Q : RibbonPicture κ Coupon I M}
    (hP : P.points ⊆ V) (hQ : Q.points ⊆ V)
    (hPv : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj)
    (hQv : ∀ d ∈ Q.ribbons, d.direction.proj = d.framed.proj)
    (h : (P.map f : RibbonPicture κ Coupon J N) = Q.map f) : P = Q := by
  have hv : ∀ {a b : TangentBundle I M}, a.proj ∈ V → b.proj ∈ V →
      tangentMap I J f a = tangentMap I J f b → a = b := fun {a b} ha hb e => by
    obtain ⟨x, v⟩ := a
    obtain ⟨y, w⟩ := b
    obtain rfl : x = y := hinj ha hb (congrArg (fun q : TangentBundle J N => q.proj) e :)
    obtain rfl : v = w := hd x ha (congrArg (fun q : TangentBundle J N => (q.2 : E')) e :)
    rfl
  refine Prod.ext ((InjOn.image_eq_image_iff (s := {d | d.framed.proj ∈ V ∧ d.direction.proj ∈ V})
    (fun a ha b hb e => ?_) (fun d hd => ?_) fun d hd => ?_).1 (congrArg ribbons h))
    ((InjOn.image_eq_image_iff (s := {c | ∀ p, c.1 p ∈ V}) (fun a ha b hb e => ?_)
      (fun c hc p => ?_) fun c hc p => ?_).1 (congrArg coupons h))
  · obtain ⟨h1, h2⟩ := Prod.mk.inj e
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    exact Prod.ext (hv ha.1 hb.1 h1) (Prod.ext (hv ha.2 hb.2 h2) h3)
  · have := hP (.inl ⟨d, hd, rfl⟩)
    exact ⟨this, by rw [hPv d hd]; exact this⟩
  · have := hQ (.inl ⟨d, hd, rfl⟩)
    exact ⟨this, by rw [hQv d hd]; exact this⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj e
    exact Prod.ext (funext fun p => hinj (ha p) (hb p) (congrFun h1 p)) h2
  · exact hP (.inr (mem_iUnion₂.2 ⟨c, hc, p, rfl⟩))
  · exact hQ (.inr (mem_iUnion₂.2 ⟨c, hc, p, rfl⟩))

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H'' L]

/-- A composite with the germ of a map along a picture gives the picture the image under that
map. -/
lemma map_map_of_eventuallyEq {g : L → M} {f : M → N} {k : L → N}
    {P : RibbonPicture κ Coupon K L} (hv : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj)
    (h : ∀ z ∈ P.points, f ∘ g =ᶠ[𝓝 z] k) (hg : ∀ z ∈ P.points, MDifferentiableAt K I g z)
    (hf : ∀ z ∈ P.points, MDifferentiableAt I J f (g z)) :
    ((P.map g : RibbonPicture κ Coupon I M).map f : RibbonPicture κ Coupon J N) = P.map k := by
  have key : ∀ a : TangentBundle K L, a.proj ∈ P.points →
      tangentMap I J f (tangentMap K I g a) = tangentMap K J k a := fun a ha => by
    refine Bundle.TotalSpace.ext (h _ ha).self_of_nhds (heq_of_eq ?_)
    show (mfderiv I J f (g a.proj) (mfderiv K I g a.proj a.2) : E') = mfderiv K J k a.proj a.2
    rw [← (h _ ha).mfderiv_eq, mfderiv_comp a.proj (hf _ ha) (hg _ ha)]
    rfl
  refine Prod.ext ?_ ?_
  · simp only [map, ribbons, image_image]
    refine image_congr fun d hd => ?_
    have hd' : d.framed.proj ∈ P.points := .inl ⟨d, hd, rfl⟩
    exact Prod.ext (key _ hd') (Prod.ext (key _ ((hv d hd).symm ▸ hd')) rfl)
  · simp only [map, coupons, image_image]
    exact image_congr fun c hc => Prod.ext
      (funext fun p => (h _ (.inr (mem_iUnion₂.2 ⟨c, hc, p, rfl⟩))).self_of_nhds) rfl

/-- The vectors of a picture of a graph sit at its points. -/
lemma proj_direction_ofGraph [IsManifold I ∞ M] (T : EmbeddedRibbonGraph κ Coupon I M) :
    ∀ d ∈ (ofGraph T).ribbons, d.direction.proj = d.framed.proj := by
  rintro _ ⟨e, t, -, r, -, rfl⟩
  rfl

end Skein.RibbonPicture

namespace EmbeddedRibbonGraph

variable [IsManifold I ∞ M]

/-- The picture of a graph holds each positive multiple of a direction. -/
theorem smul_direction_mem (T : EmbeddedRibbonGraph κ Coupon I M)
    {d : Skein.RibbonPoint κ I M} (hd : d ∈ (Skein.RibbonPicture.ofGraph T).ribbons) {a : ℝ}
    (ha : 0 < a) :
    (d.framed, ⟨d.direction.proj, a • (d.direction.2 : E)⟩, d.colour) ∈
      (Skein.RibbonPicture.ofGraph T).ribbons := by
  obtain ⟨e, t, ht, r, hr, rfl⟩ := hd
  exact ⟨e, t, ht, a * r, mul_pos ha hr,
    Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (smul_smul a r _))) rfl)⟩

/-- The ribbons of the image of the picture of a graph in a set are read off what its strands
cover there along the map. -/
theorem ribbons_map_restrict_ofGraph (T : EmbeddedRibbonGraph κ Coupon I M) (f : M → N)
    (U : Set M) : (((Skein.RibbonPicture.ofGraph T).restrict U).map f :
      Skein.RibbonPicture κ Coupon J N).ribbons =
      {d | ∃ q ∈ T.strandsAlong J f U, d.framed = q.2.1 ∧ d.colour = q.1 ∧
        d.direction.proj = q.2.1.proj ∧ (d.direction.2 : E') ∈ q.2.2} := by
  ext d
  constructor
  · rintro ⟨_, ⟨⟨e, t, ht, a, ha, rfl⟩, hU⟩, rfl⟩
    exact ⟨_, ⟨e, t, ht, hU, rfl⟩, rfl, rfl, rfl, a, ha,
      ((differential I J f (T.curve e t)).map_smul a _).symm⟩
  · rintro ⟨_, ⟨e, t, ht, hU, rfl⟩, hf, hc, hp, a, ha, hv⟩
    refine ⟨_, ⟨⟨e, t, ht, a, ha, rfl⟩, hU⟩, Prod.ext hf.symm (Prod.ext
      (Bundle.TotalSpace.ext hp.symm (heq_of_eq ?_)) hc.symm)⟩
    exact ((differential I J f (T.curve e t)).map_smul a _).trans hv

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  [IsManifold J ∞ N]

/-- A graph that covers, strands and coupons, what two others cover along two maps has as picture
the images of their pictures together. -/
theorem ofGraph_eq_union_map {T₁ : EmbeddedRibbonGraph κ Coupon I M}
    {T₂ : EmbeddedRibbonGraph κ Coupon I M'} {S : EmbeddedRibbonGraph κ Coupon J N} {f : M → N}
    {g : M' → N}
    (hs : S.strandsAlong J id univ = T₁.strandsAlong J f univ ∪ T₂.strandsAlong J g univ)
    (hc : S.couponsAlong id = T₁.couponsAlong f ∪ T₂.couponsAlong g) :
    Skein.RibbonPicture.ofGraph S =
      ((Skein.RibbonPicture.ofGraph T₁).map f).union ((Skein.RibbonPicture.ofGraph T₂).map g) := by
  refine Prod.ext ?_ ?_
  · show (Skein.RibbonPicture.ofGraph S).ribbons = Skein.RibbonPicture.ribbons _ ∪ _
    rw [← show ((Skein.RibbonPicture.ofGraph S).restrict univ).map id =
      (Skein.RibbonPicture.ofGraph S : Skein.RibbonPicture κ Coupon J N) by
        simp [Skein.RibbonPicture.map, Skein.RibbonPicture.restrict, Skein.RibbonPicture.ribbons,
          Skein.RibbonPicture.coupons, tangentMap_id],
      ← show (Skein.RibbonPicture.ofGraph T₁).restrict univ = Skein.RibbonPicture.ofGraph T₁ by
        simp [Skein.RibbonPicture.restrict, Skein.RibbonPicture.ribbons,
          Skein.RibbonPicture.coupons],
      ← show (Skein.RibbonPicture.ofGraph T₂).restrict univ = Skein.RibbonPicture.ofGraph T₂ by
        simp [Skein.RibbonPicture.restrict, Skein.RibbonPicture.ribbons,
          Skein.RibbonPicture.coupons],
      ribbons_map_restrict_ofGraph, ribbons_map_restrict_ofGraph, ribbons_map_restrict_ofGraph, hs]
    exact Set.ext fun d => ⟨fun ⟨q, hq, h⟩ => hq.imp (fun hq => ⟨q, hq, h⟩) fun hq => ⟨q, hq, h⟩,
      fun h => h.elim (fun ⟨q, hq, h⟩ => ⟨q, .inl hq, h⟩) fun ⟨q, hq, h⟩ => ⟨q, .inr hq, h⟩⟩
  · rw [← Set.image_eq_image Prod.swap_injective, ← couponsAlong_id_eq_coupons S, hc]
    simp only [Skein.RibbonPicture.map, Skein.RibbonPicture.coupons, Skein.RibbonPicture.ofGraph,
      Skein.RibbonPicture.union, ← range_comp]
    rw [Set.image_union, ← range_comp, ← range_comp]
    rfl

/-- A map that carries the strands and coupons of a graph exactly to those of another carries its
picture to that of the other. -/
theorem map_ofGraph_eq_of_strandsAlong_eq {T : EmbeddedRibbonGraph κ Coupon I M}
    {S : EmbeddedRibbonGraph κ Coupon J N} {f : M → N}
    (hs : T.strandsAlong J f univ = S.strandsAlong J id univ)
    (hc : T.couponsAlong f = S.couponsAlong id) :
    ((Skein.RibbonPicture.ofGraph T).map f : Skein.RibbonPicture κ Coupon J N) =
      Skein.RibbonPicture.ofGraph S := by
  rw [ofGraph_eq_union_map (T₁ := T) (T₂ := T) (f := f) (g := f) (S := S)
    (by rw [union_self, hs]) (by rw [union_self, hc])]
  exact (Prod.ext (union_self _) (union_self _)).symm

end EmbeddedRibbonGraph

end Canon

end
