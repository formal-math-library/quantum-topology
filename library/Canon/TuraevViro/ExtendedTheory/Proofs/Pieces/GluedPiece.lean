/-
Two pieces glued along the prism over their common curve.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumComplex
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.CollapsedWhisker
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.LiftedOrderings
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandChain
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Glue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.PrismPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.RimOfEnd

/-!
# The banded surface of a glued piece

A piece glued from two along the prism over their common curve is, on triangulated surfaces,
banded along that curve: its part is the disjoint union of the surfaces of the two, closed by
discs, and the successor on the rims follows the free sides of the second.

## Main definitions

* `Piece.outVertex`, `Piece.inVertex`: the vertices of the two curves on the surface of a piece.
* `Piece.surfaceMap`: a map of the vertices of two pieces read on their surfaces.

## Main results

* `Piece.IsPrismPiece.banded`: the glued piece is banded along the common curve.
* `Piece.IsPrismPiece.exists_partClosure`: its part is the union of the two surfaces with discs.
* `Piece.IsPrismPiece.full_left`: the first piece is a full subcomplex.
-/

open Set Function BordismB DefectTQFT TuraevViro AbstractSimplicialComplex TriangulationB
open PreAbstractSimplicialComplex TuraevViro.Surfaces TuraevViro.Excision
open ShortProofs.TuraevViro (IsPrismGlued bandVertex)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

/-- A triangulation glued along a prism, in other names of the three triangulations. -/
theorem isPrismGlued_congr {m : ℕ} {X XA XR Y : Type*} [TopologicalSpace X] [TopologicalSpace XA]
    [TopologicalSpace XR] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
    {C C' : TriangulationB X} {A A' : TriangulationB XA} {R R' : TriangulationB XR}
    {T : TriangulationB Y} {a : Fin T.numVertices → Fin A.numVertices}
    {b : Fin T.numVertices → Fin R.numVertices} {jA : XA → X} {jR : XR → X}
    {jT : PrismSpace m Y → X} {gA : Fin A.numVertices → Fin C.numVertices}
    {gR : Fin R.numVertices → Fin C.numVertices} (h : IsPrismGlued C A R T a b jA jR jT gA gR)
    (hC : C' = C) (hA : A' = A) (hR : R' = R) :
    IsPrismGlued C' A' R' T (Fin.cast (congrArg TriangulationB.numVertices hA).symm ∘ a)
      (Fin.cast (congrArg TriangulationB.numVertices hR).symm ∘ b) jA jR jT
      (fun x => Fin.cast (congrArg TriangulationB.numVertices hC).symm
        (gA (Fin.cast (congrArg TriangulationB.numVertices hA) x)))
      (fun y => Fin.cast (congrArg TriangulationB.numVertices hC).symm
        (gR (Fin.cast (congrArg TriangulationB.numVertices hR) y))) := by
  subst hC hA hR
  exact h

namespace Piece

variable {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {f : BordismB M N} (P : Piece A B f)

/-- The complex of the surface of a piece. -/
abbrev complex : PreAbstractSimplicialComplex (Fin P.surface.triangulation.numVertices) :=
  P.surface.triangulation.complex.toPreAbstractSimplicialComplex

/-- The positive orderings of the surface of a piece. -/
abbrev orderings : Set (Fin 3 → Fin P.surface.triangulation.numVertices) :=
  {s | P.surface.triangulation.IsPositiveOrdering (orientBy false f.bendIn.orientation) s}

/-- The vertex of the surface at a vertex of the outgoing curve. -/
def outVertex (u : Fin B.triangulation.numVertices) : Fin P.surface.triangulation.numVertices :=
  Fin.cast (congrArg TriangulationB.numVertices P.surface_triangulation).symm (P.ι₁ u)

/-- The vertex of the surface at a vertex of the incoming curve. -/
def inVertex (u : Fin A.triangulation.numVertices) : Fin P.surface.triangulation.numVertices :=
  Fin.cast (congrArg TriangulationB.numVertices P.surface_triangulation).symm (P.ι₀ u)

/-- A triangulated surface with the triangulation of a piece is coherent with the curves as
rims, its free sides start on them, and its marked vertices are the marks. -/
theorem surface_spec : ∀ (S : SurfaceTriangulation false f.bendIn (B.sum A.reverse).point)
    (hS : S.triangulation = P.T),
    IsCoherent S.triangulation.complex.toPreAbstractSimplicialComplex
        {s | S.triangulation.IsPositiveOrdering (orientBy false f.bendIn.orientation) s} ∧
      IsRim S.triangulation.complex.toPreAbstractSimplicialComplex
        {s | S.triangulation.IsPositiveOrdering (orientBy false f.bendIn.orientation) s}
        B.triangulation (Fin.cast (congrArg TriangulationB.numVertices hS).symm ∘ P.ι₁) ∧
      IsRim S.triangulation.complex.toPreAbstractSimplicialComplex
        {s | S.triangulation.IsPositiveOrdering (orientBy false f.bendIn.orientation) s}
        A.triangulation (Fin.cast (congrArg TriangulationB.numVertices hS).symm ∘ P.ι₀) ∧
      (∀ d : S.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        IsFree {s | S.triangulation.IsPositiveOrdering (orientBy false f.bendIn.orientation) s} d →
          (∃ u, d.1.1 = Fin.cast (congrArg TriangulationB.numVertices hS).symm (P.ι₁ u)) ∨
            ∃ u, d.1.1 = Fin.cast (congrArg TriangulationB.numVertices hS).symm (P.ι₀ u)) ∧
      ∀ a, S.marked a = Fin.cast (congrArg TriangulationB.numVertices hS).symm
        (P.bend.ι₁ ((B.sum A.reverse).mark a)) := by
  rintro ⟨K, sm, mk, hmk, D⟩ hS
  dsimp only at hS
  subst hS
  refine ⟨P.isCoherent, P.isRim_out, P.isRim_in, fun d hd => ?_, fun a => ?_⟩
  · obtain ⟨u, x, hd₁, -, -⟩ := TuraevViro.Surfaces.exists_of_isFree P.bend hd
    rcases exists_inlV_or_inrV u with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · exact Or.inl ⟨v, (congrArg Prod.fst hd₁).trans (sumCasesV_inlV _ _ v)⟩
    · exact Or.inr ⟨v, (congrArg Prod.fst hd₁).trans (sumCasesV_inrV _ _ v)⟩
  · show mk a = P.bend.ι₁ ((B.sum A.reverse).mark a)
    obtain ⟨y, hy, hye⟩ := ((B.sum A.reverse).simplex_mark a).ge (Set.mem_singleton _)
    obtain ⟨y', hy'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
      P.bend.strictMono₁.injective (fun s hs => (P.bend.mem_iff₁ s).2 hs) y
    obtain ⟨z, hz, hze⟩ := (hmk a).ge (Set.mem_singleton _)
    obtain rfl : z = y' := P.T.toHomeomorph.injective (hze.trans (Eq.symm ((P.bend.apply₁ y y'
      fun v => (congrFun hy' _).trans (P.bend.strictMono₁.injective.extend_apply _ _ v)).trans
        ((congrArg f.bendIn.outEnd hye).trans (congrArg (fun t => f.bendIn.outCollar
          (t, (B.sum A.reverse).point a))
          (halfLineMk_zero_eq (t := (⟨0, le_rfl⟩ : EuclideanHalfSpace 1)) rfl))))))
    by_contra hne
    have h0 : z.1 (mk a) = 0 := by
      refine (congrFun hy' _).trans ?_
      by_cases h : ∃ v, P.bend.ι₁ v = mk a
      · obtain ⟨v, hv⟩ := h
        refine (congrArg _ hv.symm).trans
          ((P.bend.strictMono₁.injective.extend_apply _ _ v).trans
            (hy.2 v (Finset.notMem_singleton.2 fun e => hne ?_)))
        rw [← hv, e]
      · exact extend_apply' _ _ _ h
    have h1 := hz.1.2
    rw [Finset.sum_eq_single (mk a) (fun b _ hb => hz.2 b (by simpa using hb)) (by simp),
      h0] at h1
    exact zero_ne_one h1

/-- The surface of a piece is coherent. -/
theorem isCoherent_surface : IsCoherent P.complex P.orderings :=
  (P.surface_spec _ P.surface_triangulation).1

/-- The outgoing curve is a rim of the surface. -/
theorem isRim_outVertex : IsRim P.complex P.orderings B.triangulation P.outVertex :=
  (P.surface_spec _ P.surface_triangulation).2.1

/-- The incoming curve is a rim of the surface. -/
theorem isRim_inVertex : IsRim P.complex P.orderings A.triangulation P.inVertex :=
  (P.surface_spec _ P.surface_triangulation).2.2.1

/-- A free side of the surface starts on one of the curves. -/
theorem exists_vertex_of_isFree {d : P.complex.Dart} (hd : IsFree P.orderings d) :
    (∃ u, d.1.1 = P.outVertex u) ∨ ∃ u, d.1.1 = P.inVertex u :=
  (P.surface_spec _ P.surface_triangulation).2.2.2.1 d hd

/-- The marked vertex of an outgoing letter. -/
theorem marked_out (j : B.Letter) : P.surface.marked (Sum.inl j) = P.outVertex (B.mark j) :=
  ((P.surface_spec _ P.surface_triangulation).2.2.2.2 (Sum.inl j)).trans
    (congrArg _ (sumCasesV_inlV _ _ _))

/-- The marked vertex of an incoming letter. -/
theorem marked_in (j : A.Letter) : P.surface.marked (Sum.inr j) = P.inVertex (A.mark j) :=
  ((P.surface_spec _ P.surface_triangulation).2.2.2.2 (Sum.inr j)).trans
    (congrArg _ (sumCasesV_inrV _ _ _))

/-- The two curves have no common vertex. -/
theorem inVertex_ne_outVertex (u : Fin A.triangulation.numVertices)
    (x : Fin B.triangulation.numVertices) : P.inVertex u ≠ P.outVertex x :=
  fun h => P.ne u x (Fin.cast_injective _ h)

variable {L : BordismB.ClosedOrientedManifold 1} {C : MarkedCurve L} {g : BordismB N L}
  {Y : BordismB M N} {X : BordismB M L}

/-- A map of the vertices of two pieces, read on their surfaces. -/
def surfaceMap {M' N' : BordismB.ClosedOrientedManifold 1} {A' : MarkedCurve M'}
    {B' : MarkedCurve N'} {f' : BordismB M' N'} (R : Piece A' B' f')
    (e : Fin P.T.numVertices → Fin R.T.numVertices)
    (v : Fin P.surface.triangulation.numVertices) : Fin R.surface.triangulation.numVertices :=
  Fin.cast (congrArg TriangulationB.numVertices R.surface_triangulation).symm
    (e (Fin.cast (congrArg TriangulationB.numVertices P.surface_triangulation) v))

namespace IsPrismPiece

variable {R : Piece A C X} {P} {Q : Piece B C g} {jP : f.carrier → X.carrier}
  {jQ : g.carrier → X.carrier} {jT : PrismSpace 1 N.carrier → X.carrier}
  {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices} (h : IsPrismPiece R P Q jP jQ jT gA gR)
include h

/-- The triangulated surfaces are glued along the prism. -/
theorem isPrismGlued : IsPrismGlued (m := 1) R.surface.triangulation P.surface.triangulation
    Q.surface.triangulation B.triangulation P.outVertex Q.inVertex jP jQ jT (P.surfaceMap R gA)
    (Q.surfaceMap R gR) :=
  isPrismGlued_congr h.prism R.surface_triangulation P.surface_triangulation
    Q.surface_triangulation

/-- The outgoing curve lies on the second piece. -/
theorem outVertex_eq (u : Fin C.triangulation.numVertices) :
    R.outVertex u = Q.surfaceMap R gR (Q.outVertex u) :=
  congrArg _ (congrFun h.ι₁_eq u)

/-- The incoming curve lies on the first piece. -/
theorem inVertex_eq (u : Fin A.triangulation.numVertices) :
    R.inVertex u = P.surfaceMap R gA (P.inVertex u) :=
  congrArg _ (congrFun h.ι₀_eq u)

/-- Positive orderings of the two pieces are positive on the glued one, when the embeddings
come from gluings with a cylinder between. -/
theorem orderings_of_isGluing {i₁ : f.carrier → Y.carrier}
    {i₂ : (BordismB.cylinder N).carrier → Y.carrier} {j₁ : Y.carrier → X.carrier}
    (hG₁ : BordismB.IsGluing f (BordismB.cylinder N) Y i₁ i₂)
    (hG₂ : BordismB.IsGluing Y g X j₁ jQ) (hjP : jP = j₁ ∘ i₁) :
    (∀ a b c, ![a, b, c] ∈ P.orderings →
      ![P.surfaceMap R gA a, P.surfaceMap R gA b, P.surfaceMap R gA c] ∈ R.orderings) ∧
    ∀ a b c, ![a, b, c] ∈ Q.orderings →
      ![Q.surfaceMap R gR a, Q.surfaceMap R gR b, Q.surfaceMap R gR c] ∈ R.orderings := by
  classical
  subst hjP
  have h' := h.isPrismGlued
  refine ⟨fun a b c hp => ?_, fun a b c hp => ?_⟩
  · have hp' := isPositiveOrderingOver_of_lift h'.strictMono_left.injective
      (fun s hs => (h'.faces_iff _).2 (Or.inl ⟨s, hs, rfl⟩))
      (Φ := j₁ ∘ i₁) h'.point_left (I := 𝓡∂ 2) (I₁ := 𝓡∂ 2) (M := X.bendIn.carrier)
      (M₁ := f.bendIn.carrier) (o := orientBy false X.bendIn.orientation) (π := id) (π₁ := id)
      (φ := j₁ ∘ i₁) (fun _ => rfl) (fun w hw => by
        have hw' := notMem_image_zero_of_isInteriorPoint f.isLocalDiffeomorph_outCollar hw
        have hd := hG₁.isLocalDiffeomorphAt_left w hw'
        have hi := (hd.isInteriorPoint_iff (by simp)).1 hw
        have hi' := notMem_image_zero_of_isInteriorPoint Y.isLocalDiffeomorph_outCollar hi
        have hd' := (hG₂.isLocalDiffeomorphAt_left _ hi').mdifferentiableAt (by simp)
        exact ⟨hd'.comp w (hd.mdifferentiableAt (by simp)),
          (hG₂.preservesAt_left _ hi').comp (hG₁.preservesAt_left w hw') hd'
            (hd.mdifferentiableAt (by simp))⟩) hp
    exact Set.mem_of_eq_of_mem (funext fun i => by fin_cases i <;> rfl)
      (show _ ∈ R.orderings from hp')
  · have hp' := isPositiveOrderingOver_of_lift h'.strictMono_right.injective
      (fun s hs => (h'.faces_iff _).2 (Or.inr (Or.inl ⟨s, hs, rfl⟩)))
      (Φ := jQ) h'.point_right (I := 𝓡∂ 2) (I₁ := 𝓡∂ 2) (M := X.bendIn.carrier)
      (M₁ := g.bendIn.carrier) (o := orientBy false X.bendIn.orientation) (π := id) (π₁ := id)
      (φ := jQ) (fun _ => rfl) (fun w hw => by
        have hw' := notMem_image_zero_of_isInteriorPoint g.isLocalDiffeomorph_inCollar hw
        exact ⟨(hG₂.isLocalDiffeomorphAt_right w hw').mdifferentiableAt (by simp),
          hG₂.preservesAt_right w hw'⟩) hp
    exact Set.mem_of_eq_of_mem (funext fun i => by fin_cases i <;> rfl)
      (show _ ∈ R.orderings from hp')

open Classical in
/-- A simplex on the vertices of the left piece is one of that piece. -/
theorem full_left (u : Finset (Fin P.surface.triangulation.numVertices))
    (hu : u.image (P.surfaceMap R gA) ∈ R.surface.triangulation.faces) :
    u ∈ P.surface.triangulation.faces := by
  have hp := h.isPrismGlued
  have hne : ∀ x y, (P.surfaceMap R gA) x ≠ (Q.surfaceMap R gR) y := fun x y => (hp.lt x y).ne'
  rcases (hp.faces_iff _).1 hu with ⟨t, ht, he⟩ | ⟨t, ht, he⟩ | ⟨t, ht, he⟩
  · exact Finset.image_injective hp.strictMono_left.injective he ▸ ht
  · obtain ⟨y, hy⟩ := Q.surface.triangulation.nonempty_of_mem t ht
    obtain ⟨x, -, hx⟩ :=
      Finset.mem_image.1 (he.subset (Finset.mem_image_of_mem (Q.surfaceMap R gR) hy))
    exact absurd hx (hne x y)
  · have hlow : ∀ x ∈ t,
        bandVertex (P.surfaceMap R gA) (Q.surfaceMap R gR) P.outVertex Q.inVertex x =
          P.surfaceMap R gA (P.outVertex (prismProj _ x)) := fun x hx => by
      induction x using Fin.addCases with
      | left z => rw [bandVertex, Fin.addCases_left, prismProj_castAdd]; rfl
      | right z =>
        obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (he.subset (Finset.mem_image_of_mem _ hx))
        rw [bandVertex, Fin.addCases_right] at hy
        exact absurd hy (hne y (Q.inVertex z))
    have hu' : u = (t.image (prismProj _)).image P.outVertex :=
      Finset.image_injective hp.strictMono_left.injective (he.symm.trans (by
        rw [Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun x hx => hlow x hx))
    exact hu' ▸ (P.isRim_outVertex.mem_iff _).2 ht.1

open Classical in
/-- **The glued piece is banded** along the common curve, for the successor that follows the
free sides of the second piece, when the embeddings come from gluings with a cylinder between. -/
theorem banded {i₁ : f.carrier → Y.carrier} {i₂ : (BordismB.cylinder N).carrier → Y.carrier}
    {j₁ : Y.carrier → X.carrier} (hG₁ : BordismB.IsGluing f (BordismB.cylinder N) Y i₁ i₂)
    (hG₂ : BordismB.IsGluing Y g X j₁ jQ) (hjP : jP = j₁ ∘ i₁)
    {nxt : Equiv.Perm (Fin B.triangulation.numVertices)}
    (hnxt : ∀ u, ∃ d : Q.complex.Dart, IsFree Q.orderings d ∧
      d.1 = (Q.inVertex u, Q.inVertex (nxt u))) :
    IsBanded R.complex R.orderings
      (imageUnion P.complex Q.complex (P.surfaceMap R gA) (Q.surfaceMap R gR))
      (partOrientation R.orderings
        (imageUnion P.complex Q.complex (P.surfaceMap R gA) (Q.surfaceMap R gR)))
      (P.surfaceMap R gA ∘ P.outVertex) (Q.surfaceMap R gR ∘ Q.inVertex) B.letter nxt := by
  subst hjP
  have hp := h.isPrismGlued
  have hA : ∀ s ∈ P.complex.faces, s.image (P.surfaceMap R gA) ∈ R.complex.faces :=
    fun s hs => (hp.faces_iff _).2 (Or.inl ⟨s, hs, rfl⟩)
  have hR : ∀ s ∈ Q.complex.faces, s.image (Q.surfaceMap R gR) ∈ R.complex.faces :=
    fun s hs => (hp.faces_iff _).2 (Or.inr (Or.inl ⟨s, hs, rfl⟩))
  obtain ⟨hpA, hpR⟩ := h.orderings_of_isGluing hG₁ hG₂ rfl
  have hne : ∀ x y, P.surfaceMap R gA x ≠ Q.surfaceMap R gR y := fun x y => (hp.lt x y).ne'
  obtain ⟨nxt', hnxt', hb⟩ := exists_isBanded (fun _ hs => card_le_of_chartedSpace (n := 1) _ hs)
    R.isCoherent_surface P.isCoherent_surface Q.isCoherent_surface hp.strictMono_left
    hp.strictMono_right (fun x y => hp.lt y x) hp.cover P.isRim_outVertex.strictMono
    (fun s hs => (P.isRim_outVertex.mem_iff s).2 hs) Q.isRim_inVertex hA hR
    (fun s hs => (hp.faces_iff _).2 (Or.inr (Or.inr ⟨s, hs, rfl⟩)))
    (fun s hs => (hp.faces_iff s).1 hs) hpA hpR
    (fun d hd u => by
      rcases R.exists_vertex_of_isFree hd with ⟨x, hx⟩ | ⟨x, hx⟩
      · rw [hx, h.outVertex_eq]
        exact ⟨(hne _ _).symm, fun e =>
          Q.inVertex_ne_outVertex u x (hp.strictMono_right.injective e).symm⟩
      · rw [hx, h.inVertex_eq]
        exact ⟨fun e => P.inVertex_ne_outVertex x u (hp.strictMono_left.injective e),
          hne _ _⟩)
    B.letter B.letter_eq B.connected
  rwa [Q.isRim_inVertex.successor_unique Q.isCoherent_surface hnxt hnxt']

open Classical in
/-- **The part is the union of the two surfaces**, with their discs. -/
theorem exists_partClosure {nxt : Equiv.Perm (Fin B.triangulation.numVertices)}
    (hpA : ∀ a b c, ![a, b, c] ∈ P.orderings →
      ![P.surfaceMap R gA a, P.surfaceMap R gA b, P.surfaceMap R gA c] ∈ R.orderings)
    (hpR : ∀ a b c, ![a, b, c] ∈ Q.orderings →
      ![Q.surfaceMap R gR a, Q.surfaceMap R gR b, Q.surfaceMap R gR c] ∈ R.orderings)
    (hb : IsBanded R.complex R.orderings
      (imageUnion P.complex Q.complex (P.surfaceMap R gA) (Q.surfaceMap R gR))
      (partOrientation R.orderings
        (imageUnion P.complex Q.complex (P.surfaceMap R gA) (Q.surfaceMap R gR)))
      (P.surfaceMap R gA ∘ P.outVertex) (Q.surfaceMap R gR ∘ Q.inVertex) B.letter nxt) :
    ∃ U : DiscClosure (bandComplex R.complex
        (imageUnion P.complex Q.complex (P.surfaceMap R gA) (Q.surfaceMap R gR))
        (P.surfaceMap R gA ∘ P.outVertex) (Q.surfaceMap R gR ∘ Q.inVertex) B.letter ∅)
      (bandOrientation R.complex R.orderings
        (imageUnion P.complex Q.complex (P.surfaceMap R gA) (Q.surfaceMap R gR))
        (P.surfaceMap R gA ∘ P.outVertex) (Q.surfaceMap R gR ∘ Q.inVertex) B.letter ∅)
      (bandMarked R.surface.marked (P.surfaceMap R gA ∘ P.outVertex)
        (Q.surfaceMap R gR ∘ Q.inVertex) B.mark ∅),
      ShortProofs.TuraevViro.IsDisjointUnion U Q.surface.closure P.surface.closure
        (Q.surfaceMap R gR) (P.surfaceMap R gA)
        (rightDisc (A := A)) (leftDisc (E := C)) := by
  have hp := h.isPrismGlued
  obtain ⟨hK, hP⟩ := hb.bandComplex_empty
  refine ShortProofs.TuraevViro.exists_unionClosure Q.surface.closure P.surface.closure
    hp.strictMono_right hp.strictMono_left (fun x y => (hp.lt y x).ne)
    (fun v => (hp.cover v).symm) (fun s => ?_) (fun t => ?_) (fun t => ?_) bijective_discs
    (fun a => ?_) (fun a => ?_)
  · rw [hK]
    exact or_comm
  · refine (hP _ _ _).trans ⟨fun hq => ?_, fun hq => ⟨hpR _ _ _ hq,
      Or.inr ⟨_, t.2.2.2, by simp⟩⟩⟩
    exact (orientation_iff_of_map R.isCoherent_surface Q.isCoherent_surface hpR t.2.2.2).1 hq.1
  · refine (hP _ _ _).trans ⟨fun hq => ?_, fun hq => ⟨hpA _ _ _ hq,
      Or.inl ⟨_, t.2.2.2, by simp⟩⟩⟩
    exact (orientation_iff_of_map R.isCoherent_surface P.isCoherent_surface hpA t.2.2.2).1 hq.1
  · rcases a with c | j
    · exact (R.marked_out c).trans ((h.outVertex_eq _).trans
        (congrArg (Q.surfaceMap R gR) (Q.marked_out c).symm))
    · exact congrArg (Q.surfaceMap R gR) (Q.marked_in j).symm
  · rcases a with j | c
    · exact congrArg (P.surfaceMap R gA) (P.marked_out j).symm
    · exact (R.marked_in c).trans ((h.inVertex_eq _).trans
        (congrArg (P.surfaceMap R gA) (P.marked_in c).symm))

end IsPrismPiece

end Piece

end ShortProofs.TuraevViroExtended.Pieces
