import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Discs
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Spanning
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FamilyCrossingless
import Canon.Other.Proofs.Lemmas.Skein.MarkedDisc.Links
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpanningDirections
import Canon.Other.Proofs.Skein.Marked.MullerAlgebra

/-!
# Relations between the classes of crossingless links

The relations of the Muller algebra between classes of links, the link without crossings and with
simultaneous ends of a diagram, and the inside of an embedded disc, which is free of marked points
when these lie on the boundary.
-/

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- When the marked points lie on the boundary the inside of an embedded disc has none. -/
lemma openDisc_inter_marked_eq_empty (hS : S.BoundaryMarked)
    {f : closedBall (0 : ℂ) 1 → S.carrier} (hf : Topology.IsEmbedding f) :
    f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro x ⟨hx, hm⟩
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (openDisc_subset_interior hf hx)
    (hS hm)

namespace MullerAlgebra

variable {R : Type*} [CommRing R] {v : Rˣ} {L L' : Link S}

/-- Homotopic links have one class. -/
lemma mk_eq_of_isHomotopic (h : L.IsHomotopic L') : mk R v L = mk R v L' :=
  RingQuot.mkAlgHom_rel R (.inl ⟨_, _, h, rfl, rfl⟩)

/-- The class of the link without curves is one. -/
lemma mk_empty_eq_one : mk R v (Link.empty S) = 1 :=
  (RingQuot.mkAlgHom_rel R (s := mullerRelation S R v) (y := 1) (.inr (.inl ⟨rfl, rfl⟩))).trans
    (map_one _)

/-- The class of a superposition is the product of the classes. -/
lemma mk_mul_mk_of_isSuperposition {X Y : Link S} (h : Link.IsSuperposition X Y L) :
    mk R v X * mk R v Y = mk R v L :=
  (map_mul _ _ _).symm.trans
    (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨_, _, _, h, rfl, rfl⟩))))

/-- Links which differ in the orders of their ends have classes which differ by a power of `v`. -/
lemma mk_eq_smul_of_sameCrossings (h : L.SameCrossings L') :
    mk R v L = ((v ^ (L.endpointTwist - L'.endpointTwist) : Rˣ) : R) • mk R v L' :=
  (RingQuot.mkAlgHom_rel R (.inr (.inr (.inr (.inl ⟨_, _, h, rfl, rfl⟩))))).trans (map_smul _ _ _)

/-- A crossing is a combination of its two smoothings. -/
lemma mk_kauffman {LA LB : Link S} (h : L.IsKauffmanTriple LA LB) :
    mk R v L = ((v ^ (2 : ℤ) : Rˣ) : R) • mk R v LA + ((v ^ (-2 : ℤ) : Rˣ) : R) • mk R v LB :=
  (RingQuot.mkAlgHom_rel R (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, h, rfl, rfl⟩)))))).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _)))

/-- A loop bounding an empty disc is a number. -/
lemma mk_eq_smul_of_isUnknotRemoval (h : L.IsUnknotRemoval L') :
    mk R v L = (-((v ^ (4 : ℤ) : Rˣ) : R) - ((v ^ (-4 : ℤ) : Rˣ) : R)) • mk R v L' :=
  (RingQuot.mkAlgHom_rel R (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, h, rfl, rfl⟩))))))).trans
    (map_smul _ _ _)

/-- A link with a contractible arc at a marked point is zero. -/
lemma mk_eq_zero_of_hasMonogon (h : L.HasMonogon) : mk R v L = 0 :=
  (RingQuot.mkAlgHom_rel R (s := mullerRelation S R v) (y := 0)
    (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, h, rfl, rfl⟩))))))).trans (map_zero _)

end MullerAlgebra

namespace CurveDiagram.IsCrossingless

variable {G G' : CurveDiagram S}

/-- The link of a diagram without crossings with all ends simultaneous. -/
def flatLink (hG : G.IsCrossingless) : Link S :=
  Link.ofHeights G (fun _ => 0) fun i j s hs t ht he hne => absurd (hG i j s hs t ht he) hne

/-- The link of a diagram without crossings with simultaneous ends has no crossing data. -/
lemma flatLink_isOver (hG : G.IsCrossingless) : hG.flatLink.IsOver = fun _ _ _ => False :=
  funext fun _ => funext₂ fun _ _ =>
    eq_false (Link.not_isOver_of_const (r := 0) fun _ _ => rfl)

/-- Diagrams without crossings with the same points give homotopic links. -/
lemma flatLink_isHomotopic_of_image_eq (hG : G.IsCrossingless) (hG' : G'.IsCrossingless)
    (h : G.image = G'.image) : hG.flatLink.IsHomotopic hG'.flatLink :=
  .of_eq h (hG.flatLink_isOver.trans hG'.flatLink_isOver.symm)

/-- An isotopy of diagrams without crossings gives a homotopy of their links. -/
lemma flatLink_isHomotopic_of_isIsotopic (h : G.IsIsotopic G') (hG : G.IsCrossingless)
    (hG' : G'.IsCrossingless) : hG.flatLink.IsHomotopic hG'.flatLink := by
  suffices key : (G.IsCrossingless ↔ G'.IsCrossingless) ∧
      ∀ (a : G.IsCrossingless) (b : G'.IsCrossingless), a.flatLink.IsHomotopic b.flatLink from
    key.2 hG hG'
  clear hG hG'
  induction h with
  | rel D D' hs =>
    obtain ⟨Φ, hΦ, himg⟩ := hs
    let F : ℝ → CurveDiagram S := fun s => ⟨D.numCurves, D.isArc, fun i => Φ i s, hΦ.2.1 s⟩
    have hF : ∀ s, (F s).IsCrossingless ↔ D.IsCrossingless := fun s => hΦ.isCrossingless_iff s
    have himg' : (F 1).image = D'.image := himg
    refine ⟨(hF 1).symm.trans (isCrossingless_iff_of_image_eq himg'), fun a b => .rel _ _
      ⟨fun s => ((hF s).2 a).flatLink, fun _ => Equiv.refl _, fun _ _ => rfl, hΦ.1,
        fun _ => continuousOn_const, fun _ _ _ _ _ _ => iff_of_false (lt_irrefl _) (lt_irrefl _),
        hΦ.2.2, fun _ => eqOn_refl _ _, himg',
        (flatLink_isOver _).trans (flatLink_isOver b).symm⟩⟩
  | refl D => exact ⟨Iff.rfl, fun _ _ => .refl _⟩
  | symm D D' _ ih => exact ⟨ih.1.symm, fun a b => .symm _ _ (ih.2 b a)⟩
  | trans D E D' _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, fun a b => .trans _ _ _ (ih₁.2 a (ih₁.1.1 a)) (ih₂.2 _ b)⟩

/-- A link without crossings is its link with simultaneous ends times a power of `v`. -/
lemma exists_mk_eq_smul_flatLink {L : Link S} (hS : S.BoundaryMarked) (hL : L.IsCrossingless)
    (R : Type*) [CommRing R] (v : Rˣ) :
    ∃ n : ℤ, MullerAlgebra.mk R v L = ((v ^ n : Rˣ) : R) • MullerAlgebra.mk R v hL.flatLink := by
  refine ⟨_, MullerAlgebra.mk_eq_smul_of_sameCrossings ⟨rfl, fun x hx => ?_⟩⟩
  rw [hL.flatLink_isOver]
  funext u w
  refine eq_false fun ho => ?_
  obtain ⟨i, s, hs, j, t, ht, hi, hj, hlt, -, -⟩ := ho
  have hm : x ∉ S.marked := hx.elim id fun h hm => h (hS hm)
  obtain ⟨rfl, k, rfl⟩ := hL i j s (mem_innerDomain_of_notMem_marked hs (hi ▸ hm))
    t (mem_innerDomain_of_notMem_marked ht (hj ▸ hm)) (hi.trans hj.symm)
  refine hlt.ne ?_
  rcases hai : L.isArc i
  · simpa using (L.periodic_height i hai).int_mul k s
  · have hs' := mem_innerDomain_of_notMem_marked hs (hi ▸ hm)
    have ht' := mem_innerDomain_of_notMem_marked ht (hj ▸ hm)
    rw [hai] at hs' ht'
    have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht'.2, hs'.1]
    have h2 : (((-1 : ℤ)) : ℝ) < k := by push_cast; linarith [ht'.1, hs'.2]
    rw [Int.cast_lt] at h1 h2
    obtain rfl : k = 0 := by omega
    simp

end CurveDiagram.IsCrossingless

end Canon.MarkedSurface

end
