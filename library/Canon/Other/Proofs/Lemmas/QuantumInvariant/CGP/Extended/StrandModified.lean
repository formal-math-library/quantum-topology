import Canon.Other.Proofs.Lemmas.FiniteType.Box.Straightening
import Canon.Other.Proofs.Lemmas.Knot.Tangle.FlatteningIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraphCoverCarried
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CoverRegion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationDrawing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.StrandShear
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Modification.MirroredBox
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Steps
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Substitution
import Canon.Other.Proofs.QuantumInvariant.CGP.Extension
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ScaledCube
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GraphsAlong

/-!
# A modification of a strand keeps the value of a graph in space

A closed graph in space that runs through a box as one straight strand of projective colour, and
one that shows there two coupons composed to the identity and is the same outside, have one value.

## Main results

* `Canon.EmbeddedRibbonGraph.ribbons_restrict_eq_of_strandsAlong_eq`
* `Canon.SpaceRibbonGraph.value_eq_of_strandModified`
-/

noncomputable section

open CategoryTheory Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

open Skein Skein.RibbonExamples SlicedTangle

universe u v

namespace EmbeddedRibbonGraph

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Graphs that cover the same in a region show the same ribbons there. -/
theorem ribbons_restrict_eq_of_strandsAlong_eq {T T' : EmbeddedRibbonGraph κ Coupon I M}
    {U : Set M} (h : T.strandsAlong I id U = T'.strandsAlong I id U) :
    ((RibbonPicture.ofGraph T).restrict U).ribbons =
      ((RibbonPicture.ofGraph T').restrict U).ribbons := by
  have hid : ∀ (x : M) (w : E), (differential I I id x w : E) = w := fun x w ↦ by
    rw [differential, mfderiv_id]
    rfl
  suffices key : ∀ {A B : EmbeddedRibbonGraph κ Coupon I M},
      A.strandsAlong I id U = B.strandsAlong I id U →
        ((RibbonPicture.ofGraph A).restrict U).ribbons ⊆
          ((RibbonPicture.ofGraph B).restrict U).ribbons from (key h).antisymm (key h.symm)
  intro A B h
  rintro _ ⟨⟨e, t, ht, s, hs, rfl⟩, hU⟩
  obtain ⟨e', t', ht', hU', hq⟩ := h.subset ⟨e, t, ht, hU, rfl⟩
  simp only [hid, id_eq, Prod.mk.injEq] at hq
  obtain ⟨hcol, hband, hray⟩ := hq
  obtain ⟨a, ha, hav⟩ := hray.subset ⟨s, hs, rfl⟩
  have hp : A.curve e t = B.curve e' t' := (congrArg (fun q : TangentBundle I M ↦ q.proj) hband :)
  refine ⟨⟨e', t', ht', a, ha, Prod.ext ?_ (Prod.ext ?_ hcol)⟩, hU⟩
  · refine Bundle.TotalSpace.ext hp (heq_of_eq (((hid (A.curve e t) _).symm.trans
      (congrArg (fun q : TangentBundle I M ↦ (q.2 : E)) hband)).trans (hid (B.curve e' t') _)))
  · exact Bundle.TotalSpace.ext hp (heq_of_eq hav.symm)

end EmbeddedRibbonGraph

namespace ModifiedStrand

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {P V W : κ}
  (f : Coupon [(P, true)] [(V, true), (W, true)]) (g : Coupon [(V, true), (W, true)] [(P, true)])

private lemma directionOf_rise : directionOf (!₂[0, 0, 1 / 3] : Space) = !₂[0, 0, 1] := by
  ext k
  fin_cases k <;> simp [directionOf, EuclideanSpace.norm_eq, Fin.sum_univ_three]

private lemma deriv_leg_end (z a b : ℝ) {u : ℝ} (hu : u = 0 ∨ u = 1) :
    directionOf (deriv (leg z a b) u) = !₂[0, 0, 1] := by
  have h0 : deriv swell u = 0 := by
    rw [RibbonGraphExamples.deriv_swell_eq]
    rcases hu with rfl | rfl <;> simp
  show directionOf (deriv (fun u => (!₂[a + (b - a) * swell u, 0, z + u / 3] : Space)) u) = _
  rw [RibbonGraphExamples.deriv_vec ((hasDerivAt_swell u).const_mul (b - a) |>.const_add a)
    (hasDerivAt_const u (0 : ℝ)) (((hasDerivAt_id' u).div_const 3).const_add z)]
  simp only [h0, mul_zero]
  exact directionOf_rise

/-- At the height `0` the two coupons draw the foot of the straight segment, at the height `2` its
head. -/
lemma drawnStrands_inserted_end {z : ℝ} (hz : z = 0 ∨ z = 2)
    (q : κ × Space × Space) :
    q ∈ (inserted f g).drawnStrands ∧ q.2.1 2 = z ↔ q = (P, !₂[1, 0, z], !₂[0, 0, 1]) := by
  have hsw : swell 0 = 0 ∧ swell 1 = 1 := by simp [swell]
  rw [drawnStrands_inserted]
  constructor
  · rintro ⟨hq, rfl⟩
    simp only [legs, drawn, mem_union, mem_image] at hq
    rcases hq with ((⟨u, ⟨h₀, h₁⟩, rfl⟩ | ⟨u, ⟨h₀, h₁⟩, rfl⟩) | ⟨u, ⟨h₀, h₁⟩, rfl⟩ |
        ⟨u, ⟨h₀, h₁⟩, rfl⟩) | ⟨u, ⟨h₀, h₁⟩, rfl⟩ | ⟨u, ⟨h₀, h₁⟩, rfl⟩ <;>
      simp [leg] at hz <;> rcases hz with hz | hz
    all_goals first
      | (exfalso; linarith)
      | (obtain rfl : u = 0
         · linarith
         refine Prod.ext rfl (Prod.ext ?_ (deriv_leg_end _ _ _ (.inl rfl)))
         ext i; fin_cases i <;> simp [leg, hsw])
      | (obtain rfl : u = 1
         · linarith
         refine Prod.ext rfl (Prod.ext ?_ (deriv_leg_end _ _ _ (.inr rfl)))
         ext i; fin_cases i <;> simp [leg, hsw])
  · rintro rfl
    refine ⟨?_, by simp⟩
    simp only [legs, drawn, mem_union, mem_image]
    rcases hz with rfl | rfl
    · refine .inl (.inl (.inl ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩))
      refine Prod.ext rfl (Prod.ext ?_ (deriv_leg_end _ _ _ (.inl rfl)))
      ext i
      fin_cases i <;> simp [leg, hsw]
    · refine .inl (.inl (.inr ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩))
      refine Prod.ext rfl (Prod.ext ?_ (deriv_leg_end _ _ _ (.inr rfl)))
      ext i
      fin_cases i <;> simp [leg, hsw]
      norm_num

/-- The squares of the two coupons lie in the plane, inside the box and off its top and bottom. -/
lemma drawnCoupons_inserted_mem {q : CouponLabel κ Coupon × (Icc (0 : ℝ × ℝ) 1 → Space)}
    (hq : q ∈ (inserted f g).drawnCoupons) (p : Icc (0 : ℝ × ℝ) 1) :
    q.2 p 0 ∈ Icc (0 : ℝ) 3 ∧ q.2 p 1 = 0 ∧ q.2 p 2 ∈ Ioo (0 : ℝ) 2 := by
  obtain ⟨k, x, hx, -, hq'⟩ := hq
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := (⟨⟨p.2.1.1, p.2.1.2⟩, p.2.2.1, p.2.2.2⟩ :
    ((0 : ℝ) ≤ (p : ℝ × ℝ).1 ∧ (0 : ℝ) ≤ (p : ℝ × ℝ).2) ∧ (p : ℝ × ℝ).1 ≤ 1 ∧ (p : ℝ × ℝ).2 ≤ 1)
  rw [hq' p]
  match k, hx with
  | 0, hx =>
    cases hx
    simp [couponBox]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  | 1, hx =>
    cases hx
    simp [couponBox]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  | n + 2, hx => simp [inserted] at hx

end ModifiedStrand

namespace SpaceRibbonGraph

open UnrolledWeightModule ColouredTriple

variable {r : ℕ} [r.AtLeastTwo] {R R' : SpaceRibbonGraph r} {P V W : UnrolledWeightModule r}
  {f : CouponColour (UnrolledWeightModule r) [(P, true)] [(V, true), (W, true)]}
  {g : CouponColour (UnrolledWeightModule r) [(V, true), (W, true)] [(P, true)]}

/-- The box of height `2` that the affine map takes onto the cube. -/
private abbrev slab : Set Space := flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1}

/-- The straight segment. -/
private abbrev segment (P : UnrolledWeightModule r) :
    Set (UnrolledWeightModule r × Space × Space) :=
  {q | ∃ z ∈ Icc (0 : ℝ) 2, q = (P, !₂[1, 0, z], !₂[0, 0, 1])}

private lemma differential_id_apply (x v : Space) :
    differential (𝓡 3) (𝓡 3) (_root_.id : Space → Space) x v = v := by
  rw [differential, mfderiv_id]
  rfl

/-- The case of a box in standard position. -/
private lemma value_eq_of_standard (hP : Projective P) (hfg : f ≫ g = 𝟙 _)
    (hs : R.1.strandsAlong (𝓡 3) _root_.id slab = placeStrand _root_.id '' segment P)
    (hs' : R'.1.strandsAlong (𝓡 3) _root_.id slab =
      placeStrand _root_.id '' (ModifiedStrand.inserted f g).drawnStrands)
    (hout : R'.1.strandsAlong (𝓡 3) _root_.id slabᶜ = R.1.strandsAlong (𝓡 3) _root_.id slabᶜ)
    (hc : R'.1.couponsAlong _root_.id = R.1.couponsAlong _root_.id ∪
      (ModifiedStrand.inserted f g).drawnCoupons)
    (hd : ∀ c, Disjoint (R.1.coupon c '' Icc 0 1) slab) : R.value = R'.value := by
  classical
  obtain ⟨ε₀, a₀, b₀, c₀, h₀⟩ :=
    exists_isStraightenable R.2 hs hd (z₀ := 0) ⟨le_rfl, zero_le_two⟩
  obtain ⟨ε₂, a₂, b₂, c₂, h₂⟩ :=
    exists_isStraightenable R.2 hs hd (z₀ := 2) ⟨zero_le_two, le_rfl⟩
  obtain ⟨m, δ, hδ, hsm, hinj, himm, h0, h2, h1, hrow₁, hrow₂⟩ :=
    exists_shear_isStraightRow h₀ h₂
  have hgm : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × Space => m q.1 q.2 := by
    have h := hsm.contMDiff
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at *
  have himm' : ∀ s x, Injective (mfderiv (𝓡 3) (𝓡 3) (m s) x) := fun s x => by
    rw [mfderiv_eq_fderiv]; exact himm s x
  have hm₁ : ContMDiff (𝓡 3) (𝓡 3) ∞ (m 1) := hgm.comp (contMDiff_const.prodMk contMDiff_id)
  have hiso : ∀ G : SpaceRibbonGraph r, ∃ G₂ : SpaceRibbonGraph r, G.IsIsotopic G₂ ∧
      RibbonPicture.ofGraph G₂.1 = ((RibbonPicture.ofGraph G.1).map (m 1) :
        SpacePicture _ _).map (flatten 3 2) := fun G => by
    obtain ⟨G₂, hG₂, he⟩ := exists_isIsotopic_flatPicture
      (ClosedEmbeddedRibbonGraph.map G hm₁ (hinj 1) (himm' 1)) (W := 3) (N := 2) (by norm_num)
      two_pos
    refine ⟨G₂, .trans _ _ _ (ClosedEmbeddedRibbonGraph.isIsotopic_map G hgm hinj himm' h0) hG₂,
      he.trans ?_⟩
    rw [flatPicture]
    exact congrArg _ (EmbeddedRibbonGraph.ofGraph_map G.1 hm₁ (hinj 1) (himm' 1))
  obtain ⟨R₂, hR₂, heR⟩ := hiso R
  obtain ⟨R₂', hR₂', heR'⟩ := hiso R'
  -- the shear rests on the slab
  have hpre : ∀ U : Set Space, (∀ p q : Space, p 2 = q 2 → p ∈ U → q ∈ U) → m 1 ⁻¹' U = U :=
    fun U hU => Set.ext fun p => ⟨fun h => hU _ _ (h2 1 p) h, fun h => hU _ _ (h2 1 p).symm h⟩
  have hslab : m 1 ⁻¹' slab = slab := by
    ext p
    rw [mem_preimage]
    constructor
    · intro h
      have hp : p 2 ∈ Icc (0 : ℝ) 2 := h2 1 p ▸ (mem_preimage_flatten.1 h).2.2
      rwa [(h1 p hp).1] at h
    · intro h
      rwa [(h1 p (mem_preimage_flatten.1 h).2.2).1]
  have hrest : ∀ (G : SpaceRibbonGraph r),
      (∀ c ∈ ((RibbonPicture.ofGraph G.1).restrict slab).coupons, ∀ p, c.1 p 2 ∈ Icc (0 : ℝ) 2) →
      ((RibbonPicture.ofGraph G.1).restrict slab).map (m 1) =
        ((RibbonPicture.ofGraph G.1).restrict slab : SpacePicture _ _) := fun G hG => by
    refine Prod.ext (Set.ext fun d => ?_) (Set.ext fun c => ?_)
    · have key : ∀ d ∈ ((RibbonPicture.ofGraph G.1).restrict slab).ribbons,
          (tangentMap (𝓡 3) (𝓡 3) (m 1) d.framed, tangentMap (𝓡 3) (𝓡 3) (m 1) d.direction,
            d.colour) = d := by
        rintro _ ⟨⟨e, t, ht, s, hs, rfl⟩, hU⟩
        have hb : (G.1.band e t).proj 2 ∈ Icc (0 : ℝ) 2 := (mem_preimage_flatten.1 hU).2.2
        obtain ⟨hfix, hd1⟩ := h1 _ hb
        have hmd : ∀ w : Space, (mfderiv (𝓡 3) (𝓡 3) (m 1) (G.1.band e t).proj w : Space) = w :=
          fun w => by rw [mfderiv_eq_fderiv]; exact hd1 w
        exact Prod.ext (Bundle.TotalSpace.ext hfix (heq_of_eq (hmd _))) (Prod.ext
          (Bundle.TotalSpace.ext hfix (heq_of_eq (hmd _))) rfl)
      constructor
      · rintro ⟨d, hd, rfl⟩
        show (tangentMap (𝓡 3) (𝓡 3) (m 1) d.framed, tangentMap (𝓡 3) (𝓡 3) (m 1) d.direction,
          d.colour) ∈ _
        rw [key d hd]
        exact hd
      · exact fun hd => ⟨d, hd, key d hd⟩
    · have key : ∀ c ∈ ((RibbonPicture.ofGraph G.1).restrict slab).coupons,
          (m 1 ∘ c.1, c.2) = c := fun c hc =>
        Prod.ext (funext fun p => (h1 _ (hG c hc p)).1) rfl
      constructor
      · rintro ⟨c, hc, rfl⟩
        show (m 1 ∘ c.1, c.2) ∈ _
        rw [key c hc]
        exact hc
      · exact fun hc => ⟨c, hc, key c hc⟩
  -- the coupons
  have hswap : ∀ G : SpaceRibbonGraph r, ∀ c, c ∈ (RibbonPicture.ofGraph G.1).coupons ↔
      (c.2, c.1) ∈ G.1.couponsAlong _root_.id := fun G c =>
    ⟨fun ⟨i, hi⟩ => ⟨i, by rw [← hi]; rfl⟩, fun ⟨i, hi⟩ => ⟨i, by
      simp only [Prod.mk.injEq] at hi; exact Prod.ext hi.2 hi.1⟩⟩
  have hdrawn : ∀ q ∈ (ModifiedStrand.inserted f g).drawnCoupons, ∀ p,
      q.2 p ∈ slab ∧ q.2 p 2 ∈ Ioo (0 : ℝ) 2 := fun q hq p => by
    obtain ⟨a, b, c⟩ := ModifiedStrand.drawnCoupons_inserted_mem f g hq p
    exact ⟨mem_preimage_flatten.2 ⟨a, by simp [b], c.1.le, c.2.le⟩, c⟩
  have hcR : ((RibbonPicture.ofGraph R.1).restrict slab).coupons = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨⟨i, hi⟩, p, hp⟩ => by
      subst hi
      exact disjoint_left.1 (hd i) ⟨p, p.2, rfl⟩ hp
  have hcR' : ((RibbonPicture.ofGraph R'.1).restrict slab).coupons =
      (fun q => (q.2, q.1)) '' (ModifiedStrand.inserted f g).drawnCoupons := by
    ext c
    constructor
    · rintro ⟨hmem, p, hp⟩
      rcases hc ▸ (hswap R' c).1 hmem with h | h
      · exact absurd ((hcR ▸ ⟨(hswap R c).2 h, p, hp⟩ : c ∈ (∅ : Set _))) (notMem_empty c)
      · exact ⟨_, h, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(hswap R' _).2 (hc ▸ .inr hq), ⟨0, by simp⟩, (hdrawn q hq _).1⟩
  have hmid : ∀ {G G₂ : SpaceRibbonGraph r}, RibbonPicture.ofGraph G₂.1 =
      ((RibbonPicture.ofGraph G.1).map (m 1) : SpacePicture _ _).map (flatten 3 2) →
      (∀ c ∈ ((RibbonPicture.ofGraph G.1).restrict slab).coupons, ∀ p, c.1 p 2 ∈ Icc (0 : ℝ) 2) →
      (RibbonPicture.ofGraph G₂.1).restrict {z | ∀ k, |z k| ≤ 1} =
        (flatPicture G.1 3 2).restrict {z | ∀ k, |z k| ≤ 1} := fun {G G₂} he hG => by
    rw [he, flatPicture, RibbonPicture.restrict_map, RibbonPicture.restrict_map,
      RibbonPicture.restrict_map]
    show ((((RibbonPicture.ofGraph G.1).restrict (m 1 ⁻¹' slab)).map (m 1) : SpacePicture _ _).map
      (flatten 3 2) : SpacePicture _ _) = _
    rw [hslab, hrest G hG]
  have hin : IsDrawing ((RibbonPicture.ofGraph R₂.1).restrict {z | ∀ k, |z k| ≤ 1})
      (SlicedTangle.id [(P, true)]) := by
    rw [hmid heR fun c hc => absurd (hcR ▸ hc) (notMem_empty c)]
    exact ModifiedStrand.isDrawing_straight hs hcR
  have hin' : IsDrawing ((RibbonPicture.ofGraph R₂'.1).restrict {z | ∀ k, |z k| ≤ 1})
      (ModifiedStrand.inserted f g) := by
    rw [hmid heR' fun c hc p => ?_]
    · exact ModifiedStrand.isDrawing_inserted f g hs' hcR'
    · rw [hcR'] at hc
      obtain ⟨q, hq, rfl⟩ := hc
      exact Ioo_subset_Icc_self (hdrawn q hq p).2
  -- outside
  have hsame : ∀ U : Set Space, R'.1.strandsAlong (𝓡 3) _root_.id U =
      R.1.strandsAlong (𝓡 3) _root_.id U →
      (∀ q ∈ (ModifiedStrand.inserted f g).drawnCoupons, ∀ p, q.2 p ∉ U) →
      (RibbonPicture.ofGraph R.1).restrict U = (RibbonPicture.ofGraph R'.1).restrict U :=
    fun U hU hq => Prod.ext
      (EmbeddedRibbonGraph.ribbons_restrict_eq_of_strandsAlong_eq hU.symm) <| Set.ext fun c =>
      ⟨fun ⟨hm, hp⟩ => ⟨(hswap R' c).2 (hc ▸ .inl ((hswap R c).1 hm)), hp⟩,
        fun ⟨hm, p, hp⟩ => ⟨(hswap R c).2 ((hc ▸ (hswap R' c).1 hm).resolve_right
          fun h => hq _ h p hp), p, hp⟩⟩
  set O : Set Space := {z | z 1 ≤ -1 ∨ 1 ≤ z 1}
  set O' : Set Space := flatten 3 2 ⁻¹' O
  have hO' : ∀ p : Space, p ∈ O' ↔ p 2 ≤ 0 ∨ 2 ≤ p 2 := fun p => by
    simp only [O', O, mem_preimage, mem_ofPred_eq, flatten_one]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  have hOs : R'.1.strandsAlong (𝓡 3) _root_.id O' = R.1.strandsAlong (𝓡 3) _root_.id O' := by
    rw [show O' = O' ∩ slabᶜ ∪ slab ∩ O' by
        rw [inter_comm slab, ← inter_union_distrib_left, compl_union_self, inter_univ],
      EmbeddedRibbonGraph.strandsAlong_union, EmbeddedRibbonGraph.strandsAlong_union,
      EmbeddedRibbonGraph.strandsAlong_eq_of_subset hout inter_subset_right,
      EmbeddedRibbonGraph.strandsAlong_inter R'.1 slab O',
      EmbeddedRibbonGraph.strandsAlong_inter R.1 slab O',
      hs', hs]
    congr 1
    ext q
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hp⟩
      obtain ⟨e, t, -, hU, e'⟩ :=
        hs'.symm.subset (mem_image_of_mem (placeStrand _root_.id) ha)
      have hp2 : a.2.1 2 ∈ Icc (0 : ℝ) 2 := by
        have := (congrArg (fun q => q.2.1.proj) e' :)
        exact (show a.2.1 = R'.1.curve e t from this) ▸ (mem_preimage_flatten.1 hU).2.2
      rcases (hO' _).1 hp with h | h
      · have hz : a.2.1 2 = 0 := le_antisymm h hp2.1
        refine ⟨⟨a, ⟨0, ⟨le_rfl, zero_le_two⟩, ?_⟩, rfl⟩, hp⟩
        exact (ModifiedStrand.drawnStrands_inserted_end f g (.inl rfl) a).1 ⟨ha, hz⟩
      · have hz : a.2.1 2 = 2 := le_antisymm hp2.2 h
        refine ⟨⟨a, ⟨2, ⟨zero_le_two, le_rfl⟩, ?_⟩, rfl⟩, hp⟩
        exact (ModifiedStrand.drawnStrands_inserted_end f g (.inr rfl) a).1 ⟨ha, hz⟩
    · rintro ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, hp⟩
      refine ⟨⟨_, ((ModifiedStrand.drawnStrands_inserted_end f g (z := z) ?_ _).2 rfl).1, rfl⟩, hp⟩
      have hp' := (hO' _).1 hp
      simp [placeStrand] at hp'
      exact hp'.imp (fun h => le_antisymm h hz.1) fun h => le_antisymm hz.2 h
  have hO'' : m 1 ⁻¹' O' = O' := hpre O' fun p q h => by simp only [hO', h, imp_self]
  have hrows : (RibbonPicture.ofGraph R₂.1).restrict O =
      (RibbonPicture.ofGraph R₂'.1).restrict O := by
    rw [heR, heR', RibbonPicture.restrict_map, RibbonPicture.restrict_map,
      RibbonPicture.restrict_map, RibbonPicture.restrict_map]
    show ((((RibbonPicture.ofGraph R.1).restrict (m 1 ⁻¹' O')).map (m 1) : SpacePicture _ _).map
      (flatten 3 2) : SpacePicture _ _) = _
    rw [hO'', hsame O' hOs fun q hq p h => ?_, ← hO'']
    rcases (hO' _).1 h with h | h <;> linarith [(hdrawn q hq p).2.1, (hdrawn q hq p).2.2]
  have htrans : ∀ {a b : ℝ}, b ≤ -1 ∨ 1 ≤ a →
      IsStraightRow (RibbonPicture.ofGraph R₂.1) [(P, true)] (fun _ => -(1 / 3)) a b →
      IsStraightRow (RibbonPicture.ofGraph R₂'.1) [(P, true)] (fun _ => -(1 / 3)) a b := by
    intro a b hab h
    have hsub : columnBox a b ⊆ O := fun z hz =>
      hab.imp (fun h => hz.2.2.2.trans h) fun h => h.trans hz.2.2.1
    refine ⟨h.strictMono, h.abs_lt, eq_empty_of_forall_notMem fun c ⟨hm, p, hp⟩ => ?_,
      fun j y hy => ?_, fun d hd hU => h.straight d ?_ hU⟩
    · have := (congrArg RibbonPicture.coupons hrows).symm.subset
        (show c ∈ ((RibbonPicture.ofGraph R₂'.1).restrict O).coupons from ⟨hm, p, hsub hp⟩)
      exact h.coupons.subset ⟨this.1, p, hp⟩
    · obtain ⟨d, hd, he⟩ := h.covered j y hy
      have hdO : d.framed.proj ∈ O := by
        rw [show d.framed.proj = _ from he]
        exact hsub (h.mem_columnBox j hy)
      exact ⟨d, ((congrArg RibbonPicture.ribbons hrows).subset
        (show d ∈ ((RibbonPicture.ofGraph R₂.1).restrict O).ribbons from ⟨hd, hdO⟩)).1, he⟩
    · exact ((congrArg RibbonPicture.ribbons hrows).symm.subset
        (show d ∈ ((RibbonPicture.ofGraph R₂'.1).restrict O).ribbons from ⟨hd, hsub hU⟩)).1
  rw [← heR] at hrow₁ hrow₂
  have hout₂ : (RibbonPicture.ofGraph R₂.1).restrict {z | ∀ k, |z k| ≤ 1}ᶜ =
      (RibbonPicture.ofGraph R₂'.1).restrict {z | ∀ k, |z k| ≤ 1}ᶜ := by
    rw [heR, heR', RibbonPicture.restrict_map, RibbonPicture.restrict_map,
      RibbonPicture.restrict_map, RibbonPicture.restrict_map, preimage_compl, preimage_compl,
      hslab, hsame slabᶜ hout fun q hq p h => h (hdrawn q hq p).1]
  have hsum := sum_mul_value_eq_zero_of_substitution ![R₂, R₂'] ![1, -1]
    ![SlicedTangle.id [(P, true)], ModifiedStrand.inserted f g]
    (by
      intro i j
      fin_cases i <;> fin_cases j
      exacts [rfl, hout₂, hout₂.symm, rfl])
    (by intro i; fin_cases i; exacts [hin, hin'])
    hδ (x := fun _ => -(1 / 3)) (x' := fun _ => -(1 / 3))
    (by
      intro i
      fin_cases i
      exacts [⟨hrow₁, hrow₂⟩, ⟨htrans (.inl le_rfl) hrow₁, htrans (.inr le_rfl) hrow₂⟩])
    ⟨(P, true), by simp, hP⟩
    (by
      have heval : (ModifiedStrand.inserted f g).eval id (fun _ _ h => h) =
          𝟙 (endsObject id [(P, true)]) := by
        show ((SlicedTangle.couponDiagram f).comp (SlicedTangle.couponDiagram g)).eval id
          (fun _ _ h => h) = _
        rw [SlicedTangle.eval_comp, SlicedTangle.eval_couponDiagram,
          SlicedTangle.eval_couponDiagram, hfg]
      rw [Fin.sum_univ_two]
      show (1 : ℂ) • (SlicedTangle.id [(P, true)]).eval id (fun _ _ h => h) +
        (-1 : ℂ) • (ModifiedStrand.inserted f g).eval id (fun _ _ h => h) = 0
      rw [heval, eval_id, ← add_smul, add_neg_cancel, zero_smul])
  rw [Fin.sum_univ_two] at hsum
  simp at hsum
  rw [value_eq_of_isIsotopic hR₂, value_eq_of_isIsotopic hR₂']
  linear_combination hsum

/-- What a moved graph covers in a region. -/
private lemma strandsAlong_moved (G : SpaceRibbonGraph r) (ψ : AmbientIsotopy) (U : Set Space) :
    (G.moved ψ).1.strandsAlong (𝓡 3) _root_.id U =
      EmbeddedRibbonGraph.pushStrand (𝓡 3) (ψ.toFun 1) ''
        G.1.strandsAlong (𝓡 3) _root_.id (ψ.toFun 1 ⁻¹' U) := by
  have hh : MDifferentiable (𝓡 3) (𝓡 3) (ψ.toFun 1) :=
    (ψ.smooth_at 1).contMDiff.mdifferentiable (by simp)
  rw [← univ_inter U, EmbeddedRibbonGraph.strandsAlong_inter]
  rw [show (G.moved ψ).1.strandsAlong (𝓡 3) _root_.id univ =
      EmbeddedRibbonGraph.pushStrand (𝓡 3) (ψ.toFun 1) ''
        G.1.strandsAlong (𝓡 3) _root_.id univ from
    (G.1.strandsAlong_map (ψ.smooth_at 1).contMDiff (ψ.injective_at 1)
      (fun x => by rw [mfderiv_eq_fderiv]; exact ψ.injective_fderiv_end x)
      fun x => mdifferentiableAt_id).trans
      (G.1.strandsAlong_comp (f := _root_.id) mdifferentiable_id hh)]
  rw [preimage_inter, preimage_univ, EmbeddedRibbonGraph.strandsAlong_inter]
  ext q
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hU⟩
    exact ⟨a, ⟨ha, hU⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hU⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, hU⟩

/-- **A modified strand.** A closed graph in space that runs through a box as one straight strand
of projective colour and one that shows there two coupons composed to the identity, and is the
same outside, have one value. -/
theorem value_eq_of_strandModified {φ : Space → Space}
    (hφ : IsPositiveEmbedding (standardOrientation 3) φ) (hP : Projective P) (hfg : f ≫ g = 𝟙 _)
    (hs : R.1.strandsAlong (𝓡 3) _root_.id (φ '' modificationBox) =
      placeStrand φ '' {q | ∃ z ∈ Icc (0 : ℝ) 2, q = (P, !₂[1, 0, z], !₂[0, 0, 1])})
    (hs' : R'.1.strandsAlong (𝓡 3) _root_.id (φ '' modificationBox) =
      placeStrand φ '' (ModifiedStrand.inserted f g).drawnStrands)
    (hout : R'.1.strandsAlong (𝓡 3) _root_.id (φ '' modificationBox)ᶜ =
      R.1.strandsAlong (𝓡 3) _root_.id (φ '' modificationBox)ᶜ)
    (hc : R'.1.couponsAlong _root_.id = R.1.couponsAlong _root_.id ∪
      (fun q => (q.1, φ ∘ q.2)) '' (ModifiedStrand.inserted f g).drawnCoupons)
    (hd : ∀ c, Disjoint (R.1.coupon c '' Icc 0 1) (φ '' modificationBox)) :
    R.value = R'.value := by
  -- standard position
  let a : Fin 3 → ℝ := ![1, 1 / 2, 1]
  let L : Space →L[ℝ] Space := axisScale ![1, 2, 1]
  have ha : ∀ i, 0 < a i := fun i => by fin_cases i <;> simp [a]
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_eqOn_id (hφ.comp_axisAffine ha 0)
    (isCompact_closedBall (0 : Space) 10)
  set h := ψ.toFun 1
  have hL : ∀ y, L y ∈ Metric.closedBall (0 : Space) 10 → h (φ y) = L y := fun y hy => by
    have hy' : axisAffine a 0 (L y) = y := by
      ext i
      fin_cases i <;> simp [a, L, axisAffine]
    simpa [hy'] using hψ (L y) hy
  have hLfix : ∀ x : Space, x 1 = 0 → L x = x := fun x hx => by
    ext i
    fin_cases i <;> simp [L, hx]
  have hmb : ∀ x : Space, x ∈ modificationBox ↔
      x 0 ∈ Icc (0 : ℝ) 3 ∧ x 1 ∈ Icc (-1 : ℝ) 1 ∧ x 2 ∈ Icc (0 : ℝ) 2 := fun x => Iff.rfl
  have hbox : ∀ x ∈ modificationBox, L x ∈ slab ∧ ‖L x‖ < 10 := fun x hx => by
    obtain ⟨h0, h1, h2⟩ := (hmb x).1 hx
    have e : L x 0 = x 0 ∧ L x 1 = 2 * x 1 ∧ L x 2 = x 2 := by simp [L]
    refine ⟨mem_preimage_flatten.2 ⟨e.1 ▸ h0, ?_, e.2.2 ▸ h2⟩, ?_⟩
    · rw [e.2.1]
      constructor <;> linarith [h1.1, h1.2]
    · rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num), Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, e.1, e.2.1, e.2.2]
      nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  have hpre : h ⁻¹' slab = φ '' modificationBox := by
    ext y
    constructor
    · intro hy
      obtain ⟨h0, h1, h2⟩ := mem_preimage_flatten.1 hy
      let x : Space := !₂[h y 0, h y 1 / 2, h y 2]
      have hLx : L x = h y := by
        ext i
        fin_cases i <;> simp [L, x]
        ring
      have hx : x ∈ modificationBox := (hmb x).2 ⟨by simpa [x] using h0,
        ⟨by simp [x]; linarith [h1.1], by simp [x]; linarith [h1.2]⟩, by simpa [x] using h2⟩
      exact ⟨x, hx, ψ.injective_at 1 ((hL x (by
        rw [mem_closedBall_zero_iff]; exact (hbox x hx).2.le)).trans hLx)⟩
    · rintro ⟨x, hx, rfl⟩
      rw [mem_preimage, hL x (by rw [mem_closedBall_zero_iff]; exact (hbox x hx).2.le)]
      exact (hbox x hx).1
  have hplace : ∀ q : UnrolledWeightModule r × Space × Space, q.2.1 ∈ modificationBox →
      q.2.1 1 = 0 → q.2.2 1 = 0 →
      EmbeddedRibbonGraph.pushStrand (𝓡 3) h (placeStrand φ q) = placeStrand _root_.id q := by
    intro q hq hq1 hq2
    have hd : ∀ v : Space, v 1 = 0 →
        (differential (𝓡 3) (𝓡 3) h (φ q.2.1) (differential (𝓡 3) (𝓡 3) φ q.2.1 v) : Space) = v :=
      fun v hv => by
        have hev : h ∘ φ =ᶠ[𝓝 q.2.1] L := by
          filter_upwards [(L.continuous.norm.continuousAt (x := q.2.1)).eventually
            (gt_mem_nhds (hbox _ hq).2)] with y hy
          exact hL y (by rw [mem_closedBall_zero_iff]; exact hy.le)
        have e := differential_comp (I := 𝓡 3) (J := 𝓡 3) (K := 𝓡 3)
          ((ψ.smooth_at 1).contMDiff.mdifferentiable (by simp) (φ q.2.1))
          (hφ.2.1.mdifferentiable (by simp) q.2.1)
        refine ((DFunLike.congr_fun e v).symm.trans ?_)
        show (mfderiv (𝓡 3) (𝓡 3) (h ∘ φ) q.2.1 v : Space) = v
        rw [hev.mfderiv_eq, mfderiv_eq_fderiv, L.fderiv]
        exact hLfix v hv
    have hp : h (φ q.2.1) = q.2.1 := by
      rw [hL _ (by rw [mem_closedBall_zero_iff]; exact (hbox _ hq).2.le)]
      exact hLfix _ hq1
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · refine Bundle.TotalSpace.ext hp (heq_of_eq ?_)
      exact (hd _ (by simp [planeFraming])).trans (differential_id_apply _ _).symm
    · show (fun v : Space => (differential (𝓡 3) (𝓡 3) h (φ q.2.1) v : Space)) '' _ = _
      simp only [placeStrand, image_image]
      refine image_congr fun b _ => ?_
      rw [differential_id_apply, map_smul]
      exact congrArg (b • ·) (hd _ hq2)
  have hseg : ∀ q ∈ segment P, q.2.1 ∈ modificationBox ∧ q.2.1 1 = 0 ∧ q.2.2 1 = 0 := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hmb _).2 ⟨by simp, by simp, by simpa using hz⟩, by simp, by simp⟩
  have hdrawn : ∀ q ∈ (ModifiedStrand.inserted f g).drawnStrands,
      q.2.1 ∈ modificationBox ∧ q.2.1 1 = 0 ∧ q.2.2 1 = 0 := fun q hq => by
    obtain ⟨e, t, -, ⟨x, hx, hxe⟩, e'⟩ := hs'.symm.subset (mem_image_of_mem (placeStrand φ) hq)
    have : φ q.2.1 = φ x := (congrArg (fun q => q.2.1.proj) e').trans hxe.symm
    exact ⟨hφ.1.injective this ▸ hx, ModifiedStrand.drawnStrands_inserted_planar f g hq⟩
  have hcp : ∀ q ∈ (ModifiedStrand.inserted f g).drawnCoupons, ∀ p, h (φ (q.2 p)) = q.2 p :=
    fun q hq p => by
      obtain ⟨h0, h1, h2⟩ := ModifiedStrand.drawnCoupons_inserted_mem f g hq p
      have hm : q.2 p ∈ modificationBox := (hmb _).2 ⟨h0, by simp [h1], h2.1.le, h2.2.le⟩
      rw [hL _ (by rw [mem_closedBall_zero_iff]; exact (hbox _ hm).2.le)]
      exact hLfix _ h1
  have hmoved : ∀ G : SpaceRibbonGraph r, G.IsIsotopic (G.moved ψ) := fun G => by
    have hg : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Space => ψ.toFun p.1 p.2 := by
      have h2 := ψ.smooth.contMDiff
      rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at *
    refine ClosedEmbeddedRibbonGraph.isIsotopic_map (g := ψ.toFun) G hg ψ.injective_at
      (fun s x => ?_) ψ.map_zero
    rw [mfderiv_eq_fderiv]
    have d1 := (ψ.smooth_at s).differentiable (by simp) x
    have d2 := (ψ.smooth_inv_at s).differentiable (by simp) (ψ.toFun s x)
    have e := (d2.hasFDerivAt.comp x d1.hasFDerivAt).unique
      ((funext (ψ.left_inv s) : ψ.invFun s ∘ ψ.toFun s = _root_.id) ▸ hasFDerivAt_id x)
    exact LeftInverse.injective fun v => DFunLike.congr_fun e v
  rw [value_eq_of_isIsotopic (hmoved R), value_eq_of_isIsotopic (hmoved R')]
  refine value_eq_of_standard hP hfg ?_ ?_ ?_ ?_ fun c => ?_
  · rw [strandsAlong_moved, hpre, hs, image_image]
    exact image_congr fun q hq => hplace q (hseg q hq).1 (hseg q hq).2.1 (hseg q hq).2.2
  · rw [strandsAlong_moved, hpre, hs', image_image]
    exact image_congr fun q hq => hplace q (hdrawn q hq).1 (hdrawn q hq).2.1 (hdrawn q hq).2.2
  · rw [strandsAlong_moved, strandsAlong_moved, preimage_compl, hpre, hout]
  · show R'.1.couponsAlong h = R.1.couponsAlong h ∪ _
    rw [show h = h ∘ _root_.id from rfl, R'.1.couponsAlong_comp, R.1.couponsAlong_comp, hc,
      image_union, image_image]
    congr 1
    exact ((image_congr fun q hq => show (q.1, h ∘ φ ∘ q.2) = q from
      Prod.ext rfl (funext fun p => hcp q hq p)).trans (image_id' _))
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hm
    exact disjoint_left.1 (hd c) ⟨p, hp, rfl⟩ (hpre.subset hm)

end SpaceRibbonGraph

end Canon

end
