/-
Pieces carried along diffeomorphisms and correspondences of their ends.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelClosure
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.PositiveOrdering
import Canon.TuraevViro.ExtendedTheory.Proofs.Bridge.SurfaceOrders
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.CurveIso
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Piece

/-!
# Transport of pieces

An orientation-preserving diffeomorphism over correspondences of the marked curves carries a piece
to a piece.  The vertices may change their order; the surface closed by discs is relabelled.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.isRelabelling_of_iff`: a bijection which respects edges,
  positive triangles and marked vertices is a relabelling of the closures by discs.
* `ShortProofs.TuraevViroExtended.Pieces.exists_isRelabelling_of_reindex`: renumbered surfaces.
* `ShortProofs.TuraevViroExtended.Pieces.Piece.exists_transport`: the carried piece.
-/

open Set Function BordismB DefectTQFT TuraevViro AbstractSimplicialComplex
open TuraevViro.Surfaces (IsTriangleOrder IsFree isFree_iff side_of_mem fst_next face_next)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

section Closures

variable {n n' : ℕ} {ι ι' : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'}

/-- **A bijection which respects edges, positive triangles and marked vertices** relabels the
closures by discs: the sides of the discs are the edges without a positive triangle, and at most
one of them starts at a vertex. -/
theorem isRelabelling_of_iff (hP : IsTriangleOrder K P) (hP' : IsTriangleOrder K' P')
    (σ : Fin n ≃ Fin n') (e : ι ≃ ι')
    (hK : ∀ a b, a ≠ b → (({σ a, σ b} : Finset (Fin n')) ∈ K'.faces ↔ {a, b} ∈ K.faces))
    (hmem : ∀ a b c, ![σ a, σ b, σ c] ∈ P' ↔ ![a, b, c] ∈ P)
    (hv : ∀ a, v' (e a) = σ (v a)) : IsRelabelling S S' σ e := by
  let g : K.Dart → K'.Dart := fun d =>
    ⟨(σ d.1.1, σ d.1.2), σ.injective.ne d.2.1, (hK _ _ d.2.1).2 d.2.2⟩
  have hfree : ∀ d, IsFree P d → IsFree P' (g d) := fun d hd c' hc' => by
    obtain ⟨c, rfl⟩ := σ.surjective c'
    exact hd c ((hmem _ _ _).1 hc')
  have hnext : ∀ d, g ((S.rot⁻¹ * PreAbstractSimplicialComplex.Dart.flip K) d) =
      (S'.rot⁻¹ * PreAbstractSimplicialComplex.Dart.flip K') (g d) := by
    intro d
    by_cases hd : IsFree P d
    · obtain ⟨j, hj⟩ := (isFree_iff hP S d).1 hd
      obtain ⟨j', hj'⟩ := (isFree_iff hP' S' _).1 (hfree d hd)
      obtain ⟨i, hi⟩ := (isFree_iff hP' S' _).1
        (hfree _ ((isFree_iff hP S _).2 ⟨j, (face_next S d).trans hj⟩))
      exact S'.disc_vertex_inj _ _ _ _ hi ((face_next S' _).trans hj')
        ((congrArg σ (fst_next S d)).trans (fst_next S' (g d)).symm)
    · obtain ⟨c, hc⟩ := Classical.not_forall_not.1 hd
      refine Subtype.ext (Eq.trans ?_ (side_of_mem hP' S' (d := g d) ((hmem _ _ _).2 hc)).2.symm)
      show (σ _, σ _) = _
      rw [(side_of_mem hP S hc).2]
  refine ⟨hK, fun d d' hdd => ?_, fun a => ?_⟩
  · obtain rfl : d' = g d := Subtype.ext hdd
    have h := hnext (S.rot d).swap
    simp only [Equiv.Perm.mul_apply, PreAbstractSimplicialComplex.Dart.flip_apply,
      PreAbstractSimplicialComplex.Dart.swap_swap, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply] at h
    have h' : S'.rot (g d) = g (S.rot d) := (congrArg S'.rot h).trans (S'.rot.apply_symm_apply _)
    exact congrArg Subtype.val h'
  · obtain ⟨i, hi⟩ := (isFree_iff hP' S' _).1
      (hfree _ ((isFree_iff hP S _).2 ⟨a, S.face_discBase a⟩))
    exact congrArg Subtype.val (S'.disc_vertex_inj (S'.discBase (e a)) (g (S.discBase a)) _ _
      (S'.face_discBase _) hi ((S'.vert_discBase _).trans ((hv a).trans
        (congrArg σ (S.vert_discBase a).symm))))

end Closures

/-- Renumbering keeps the positive orderings. -/
theorem isPositiveOrderingOver_reindex_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {X : Type*} [TopologicalSpace X]
    (o : Manifold.Orientation I M) (π : M → X) (T : TriangulationB X) {n d : ℕ}
    (σ : Fin T.numVertices ≃ Fin n) (s : Fin (d + 1) → Fin T.numVertices) :
    (reindex T σ).IsPositiveOrderingOver o π (fun i => σ (s i)) ↔
      T.IsPositiveOrderingOver o π s := by
  classical
  have himg : (Finset.univ.image fun i => σ (s i)) = (Finset.univ.image s).image σ := by
    rw [Finset.image_image]
    rfl
  have hpt : ∀ (x : stdSimplex ℝ (Fin (d + 1))) (y : T.complex.stdRealization)
      (y' : (reindex T σ).complex.stdRealization),
      (y : Fin T.numVertices → ℝ) = stdSimplex.map s x →
      (y' : Fin (reindex T σ).numVertices → ℝ) = stdSimplex.map (fun i => σ (s i)) x →
      (reindex T σ).toHomeomorph y' = T.toHomeomorph y := fun x y y' hy hy' =>
    reindex_apply T σ y y' fun v => by
      rw [hy, hy']
      simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_congr (Finset.filter_congr fun i _ => σ.injective.eq_iff) fun _ _ => rfl
  constructor
  · rintro ⟨hi, hs, F, hF, hFp⟩
    refine ⟨fun a b hab => hi (congrArg σ hab),
      (mem_reindex_faces T σ).1 ((congrArg (· ∈ (reindex T σ).faces) himg).mp hs), F,
      fun t => (hF t).trans (hpt _ _ _ rfl rfl), hFp⟩
  · rintro ⟨hi, hs, F, hF, hFp⟩
    refine ⟨fun a b hab => hi (σ.injective hab),
      (congrArg (· ∈ (reindex T σ).faces) himg).mpr ((mem_reindex_faces T σ).2 hs), F,
      fun t => (hF t).trans (hpt _ _ _ rfl rfl).symm, hFp⟩

/-- **A renumbered copy of a triangulated surface** has the relabelled closure by discs. -/
theorem exists_isRelabelling_of_reindex {N N' : BordismB.ClosedOrientedManifold 1} {ι ι' : Type}
    {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
    {S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N'} {p : ι → N.carrier}
    {p' : ι' → N'.carrier}
    (T : SurfaceTriangulation false S p) (T' : SurfaceTriangulation false S' p')
    (h : S.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S'.carrier)
    (ho : S.orientation.Preserves S'.orientation h) {n : ℕ}
    (σ : Fin T.triangulation.numVertices ≃ Fin n) (e : ι ≃ ι')
    (hT : T'.triangulation = (reindex T.triangulation σ).mapHomeomorph h.toHomeomorph)
    (hp : ∀ a, h (S.outCollar (⟨0, le_rfl⟩, p a)) = S'.outCollar (⟨0, le_rfl⟩, p' (e a))) :
    ∃ τ : Fin T.triangulation.numVertices ≃ Fin T'.triangulation.numVertices,
      IsRelabelling T.closure T'.closure τ e ∧
      (∀ s, s.image τ ∈ T'.triangulation.faces ↔ s ∈ T.triangulation.faces) ∧
      ∀ (y : T.triangulation.complex.stdRealization) (y' : T'.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin T'.triangulation.numVertices → ℝ) (τ u) =
          (y : Fin T.triangulation.numVertices → ℝ) u) →
        T'.triangulation.toHomeomorph y' = h (T.triangulation.toHomeomorph y) := by
  obtain ⟨K, sm, mk, hmk, D⟩ := T'
  dsimp only at hT ⊢
  subst hT
  refine ⟨σ, ?_, fun s => mem_reindex_faces T.triangulation σ, fun y y' hy =>
    congrArg h (reindex_apply T.triangulation σ y y' hy)⟩
  refine isRelabelling_of_iff (isTriangleOrder_positive T.smooth) (isTriangleOrder_positive sm)
    σ e (fun a b _ => ?_) (fun a b c => ?_) fun a => ?_
  · show ({σ a, σ b} : Finset _) ∈ (reindex T.triangulation σ).faces ↔ _
    rw [show ({σ a, σ b} : Finset (Fin n)) = ({a, b} : Finset _).image σ by
      rw [Finset.image_insert, Finset.image_singleton]]
    exact mem_reindex_faces T.triangulation σ
  · refine (isPositiveOrderingOver_mapHomeomorph_iff (reindex T.triangulation σ) h.toHomeomorph h
      (o := orientBy false S.orientation) (π := id) (π' := id) ho (fun _ => rfl) _).trans ?_
    have hvec : (![σ a, σ b, σ c] : Fin 3 → Fin n) = fun i => σ (![a, b, c] i) :=
      funext fun i => by fin_cases i <;> rfl
    exact (iff_of_eq (congrArg (TriangulationB.IsPositiveOrderingOver (orientBy false S.orientation)
      id (reindex T.triangulation σ) (d := 2)) hvec)).trans
        (isPositiveOrderingOver_reindex_iff _ _ T.triangulation σ ![a, b, c])
  · obtain ⟨y, hy, hye⟩ := (hmk (e a)).ge (Set.mem_singleton _)
    obtain ⟨z, hz, hze⟩ := (T.simplex_marked a).ge (Set.mem_singleton _)
    obtain ⟨z', hz'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
      (T' := reindex T.triangulation σ) σ.injective
      (fun s hs => (mem_reindex_faces T.triangulation σ).2 hs) z
    have hzv : ∀ u, z'.1 (σ u) = z.1 u := fun u =>
      (congrFun hz' _).trans (σ.injective.extend_apply _ _ u)
    have hyz : y = z' := Homeomorph.injective _ (hye.trans (Eq.symm
      ((congrArg h ((reindex_apply T.triangulation σ z z' hzv).trans hze)).trans (hp a))))
    subst hyz
    by_contra hne
    have h0 : z.1 (T.marked a) = 0 := (hzv _).symm.trans
      (hy.2 _ (Finset.notMem_singleton.2 (Ne.symm hne)))
    have h1 := hz.1.2
    rw [Finset.sum_eq_single (T.marked a) (fun b _ hb => hz.2 b (by simpa using hb)) (by simp),
      h0] at h1
    exact zero_ne_one h1

/-- A correspondence of triangulations carries the vertex at a point to the vertex at its
image. -/
theorem eq_of_endIso {X' X : Type} [TopologicalSpace X'] [TopologicalSpace X]
    {T' : TriangulationB X'} {T : TriangulationB X} {φ : X' → X} (a : EndIso T' T φ)
    {u : Fin T'.numVertices} {x : X'} {z : X} (hu : T'.simplex {u} = {x})
    (hz : T.simplex {a.e u} = {z}) : φ x = z := by
  obtain ⟨y, hy, rfl⟩ := hu.ge (Set.mem_singleton _)
  obtain ⟨y', hy'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization a.e.injective
    (fun s hs => (a.mem_iff s).2 hs) y
  have hv : ∀ v, y'.1 (a.e v) = y.1 v := fun v =>
    (congrFun hy' _).trans (a.e.injective.extend_apply _ _ v)
  rw [← a.apply y y' hv]
  refine Set.eq_of_mem_singleton (hz.le ⟨y', ?_, rfl⟩)
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
  · obtain ⟨v, rfl⟩ := a.e.surjective i
    exact (hv v).symm ▸ hy.1.1 v
  · rw [← a.e.sum_comp]
    simpa only [hv] using hy.1.2
  · obtain ⟨v, rfl⟩ := a.e.surjective i
    exact (hv v).trans (hy.2 v (by simpa using hi))

namespace Piece

variable {M N M' N' : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {A' : MarkedCurve M'} {B' : MarkedCurve N'} {f : BordismB M N} {f' : BordismB M' N'}

/-- **The carried piece**: along an orientation-preserving diffeomorphism over correspondences of
the ends a piece gives a piece whose surface is the relabelled one, the letters going along. -/
theorem exists_transport (P : Piece A B f)
    (h : f.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ f'.carrier) (ho : f.orientation.Preserves f'.orientation h)
    {φ₀ : M'.carrier → M.carrier} {φ₁ : N'.carrier → N.carrier}
    (c₀ : MarkedCurve.Correspondence A' A φ₀) (c₁ : MarkedCurve.Correspondence B' B φ₁)
    (hin : ∀ x, h (f.inEnd (φ₀ x)) = f'.inEnd x) (hout : ∀ x, h (f.outEnd (φ₁ x)) = f'.outEnd x) :
    ∃ (P' : Piece A' B' f')
      (τ : Fin P.surface.triangulation.numVertices ≃ Fin P'.surface.triangulation.numVertices),
      IsRelabelling P.surface.closure P'.surface.closure τ
        (c₁.letters.sumCongr c₀.letters).symm ∧
      (∀ s, s.image τ ∈ P'.surface.triangulation.faces ↔ s ∈ P.surface.triangulation.faces) ∧
      ∀ (y : P.surface.triangulation.complex.stdRealization)
        (y' : P'.surface.triangulation.complex.stdRealization),
        (∀ u, (y' : Fin P'.surface.triangulation.numVertices → ℝ) (τ u) =
          (y : Fin P.surface.triangulation.numVertices → ℝ) u) →
        P'.surface.triangulation.toHomeomorph y' = h (P.surface.triangulation.toHomeomorph y) := by
  classical
  obtain ⟨S, hS, hST⟩ : ∃ S, S = P.surface ∧ S.triangulation = P.T :=
    ⟨_, rfl, P.surface_triangulation⟩
  rw [← hS]
  obtain ⟨K, sm, mk, hmk, D⟩ := S
  dsimp only at hST
  subst hST
  -- the vertices of the new outgoing end, then those of the incoming one
  let pos : Fin P.T.numVertices → ℕ :=
    extend (fun x => P.ι₁ (c₁.ends.e x)) (fun x => (x : ℕ))
      (extend (fun u => P.ι₀ (c₀.ends.e u))
        (fun u => B'.triangulation.numVertices + (u : ℕ)) fun _ => 0)
  have hj₁ : Injective fun x => P.ι₁ (c₁.ends.e x) :=
    P.strictMono₁.injective.comp c₁.ends.e.injective
  have hj₀ : Injective fun u => P.ι₀ (c₀.ends.e u) :=
    P.strictMono₀.injective.comp c₀.ends.e.injective
  have hpos₁ : ∀ x, pos (P.ι₁ (c₁.ends.e x)) = (x : ℕ) := fun x => hj₁.extend_apply _ _ x
  have hpos₀ : ∀ u, pos (P.ι₀ (c₀.ends.e u)) = B'.triangulation.numVertices + (u : ℕ) :=
    fun u => (extend_apply' _ _ _ fun ⟨x, hx⟩ => P.ne _ _ hx.symm).trans (hj₀.extend_apply _ _ u)
  obtain ⟨σ, hσ⟩ := exists_perm_strictMono (fun x => toLex (pos x, x))
    fun a b hab => (Prod.ext_iff.1 (toLex.injective hab)).2
  have hlt : ∀ a b, pos a < pos b → σ a < σ b := fun a b hab =>
    hσ a b (Prod.Lex.lt_iff.2 (Or.inl hab))
  let F := P.transport h c₀.ends c₁.ends hin hout σ
    (fun a b hab => hlt _ _ (by rw [hpos₀, hpos₀]; exact Nat.add_lt_add_left hab _))
    (fun a b hab => hlt _ _ (by rw [hpos₁, hpos₁]; exact hab))
  let P' : Piece A' B' f' := ⟨F, fun u x => hlt _ _ (by
    rw [hpos₀, hpos₁]
    omega)⟩
  let T₀ : SurfaceTriangulation false f.bendIn (B.sum A.reverse).point := ⟨P.T, sm, mk, hmk, D⟩
  refine ⟨P', exists_isRelabelling_of_reindex T₀ P'.surface h ho (n := P.T.numVertices) σ _
    P'.surface_triangulation fun a => ?_⟩
  rcases a with a | a
  · obtain ⟨j, rfl⟩ := c₁.letters.surjective a
    have hb : φ₁ (B'.point j) = B.point (c₁.letters j) := eq_of_endIso c₁.ends (B'.simplex_mark j)
      ((congrArg (fun v => B.triangulation.simplex {v}) (c₁.mark_eq j)).symm.trans
        (B.simplex_mark _))
    show h (f.outCollar (⟨0, le_rfl⟩, B.point (c₁.letters j))) =
      f'.outCollar (⟨0, le_rfl⟩, B'.point (c₁.letters.symm (c₁.letters j)))
    rw [Equiv.symm_apply_apply, ← hb,
      ← halfLineMk_zero_eq (t := (⟨0, le_rfl⟩ : EuclideanHalfSpace 1)) rfl]
    exact hout _
  · obtain ⟨j, rfl⟩ := c₀.letters.surjective a
    have hb : φ₀ (A'.point j) = A.point (c₀.letters j) := eq_of_endIso c₀.ends (A'.simplex_mark j)
      ((congrArg (fun v => A.triangulation.simplex {v}) (c₀.mark_eq j)).symm.trans
        (A.simplex_mark _))
    show h (f.inCollar (⟨0, le_rfl⟩, A.point (c₀.letters j))) =
      f'.inCollar (⟨0, le_rfl⟩, A'.point (c₀.letters.symm (c₀.letters j)))
    rw [Equiv.symm_apply_apply, ← hb,
      ← halfLineMk_zero_eq (t := (⟨0, le_rfl⟩ : EuclideanHalfSpace 1)) rfl]
    exact hin _

end Piece

end ShortProofs.TuraevViroExtended.Pieces

end
