/-
Triangulated surfaces carried along maps, and surfaces that cut their circles in one way.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.CircleKey
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnionMoved
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.KeyedSurface

/-!
# Carried triangulations and patterns of the circles

A map of surfaces carries a triangulation to another one when vertices, simplices, discs and points
correspond and the order of the vertices is kept along the circles.  A triangulation follows a
pattern, a triangulation of the circles, when it cuts the circles in this way with the same order
along every edge.

A triangulation of which another one agrees on the circles can be carried together with it: the two
carried triangulations agree on the circles again.  Triangulations that follow one pattern agree on
the circles after a renumbering of one of them.

## Main definitions

* `ShortProofs.TuraevViroExtended.Vectors.IsCarried`: a triangulation carried along a map.
* `ShortProofs.TuraevViroExtended.Vectors.Follows`: a triangulation that follows a pattern.

## Main results

* `ShortProofs.TuraevViroExtended.Vectors.IsCarried.exists_agree`: carried together.
* `ShortProofs.TuraevViroExtended.Vectors.Follows.exists_agree`: the renumbering.
-/

open Function Set BordismB TuraevViro PreAbstractSimplicialComplex StringNet
open ShortProofs.TuraevViroExtended.Pieces (IsRelabelling)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Vectors

variable {N N' N'' : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N'}
  {S'' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N''} {ι ι' ι'' : Type}
  {p : ι → N.carrier} {p' : ι' → N'.carrier} {p'' : ι'' → N''.carrier}

/-- The vertices of a triangulated surface. -/
abbrev Vertex (T : SurfaceTriangulation false S p) : Type :=
  Fin T.triangulation.numVertices

/-- The map `e` of surfaces carries the triangulation `T` to `U`, the vertices by `τ` and the discs
by `σ`.  The order of the vertices is kept along the discs. -/
structure IsCarried (T : SurfaceTriangulation false S p) (U : SurfaceTriangulation false S' p')
    (e : S.carrier → S'.carrier) (σ : ι ≃ ι')
    (τ : Fin T.triangulation.numVertices ≃ Fin U.triangulation.numVertices) : Prop where
  relabelling : IsRelabelling T.closure U.closure τ σ
  faces_iff : ∀ s, s.image τ ∈ U.triangulation.faces ↔ s ∈ T.triangulation.faces
  point : ∀ (y : T.triangulation.complex.stdRealization)
    (y' : U.triangulation.complex.stdRealization),
    (∀ v, (y' : Fin U.triangulation.numVertices → ℝ) (τ v) =
      (y : Fin T.triangulation.numVertices → ℝ) v) →
    U.triangulation.toHomeomorph y' = e (T.triangulation.toHomeomorph y)
  side_iff : ∀ j, ∀ d ∈ walk T.closure.toMap (T.closure.base.1 (Sum.inr j)),
    (d.1.2 < d.1.1 ↔ τ d.1.2 < τ d.1.1)

/-- The triangulation cuts the outgoing curve as `B` does, with the same order of the vertices of
every edge. -/
def Follows (T : SurfaceTriangulation false S p) (B : TriangulationB N.carrier) : Prop :=
  ∃ κ : Fin B.numVertices → Fin T.triangulation.numVertices,
    (∀ s ∈ B.faces, StrictMonoOn κ (s : Set (Fin B.numVertices))) ∧
      ∀ y : B.complex.stdRealization, T.IsCirclePoint
        (stdSimplex.map κ ⟨y, B.complex.realization_subset_stdSimplex y.2⟩) (B.toHomeomorph y)

section Circles

variable {T : SurfaceTriangulation false S p} {U : SurfaceTriangulation false S' p'}

/-- Two vertices on one edge of the circles are the ends of an edge of the surface. -/
theorem pair_mem_of_onCircles {a b : Vertex T} (h : T.OnCircles {a, b}) :
    {a, b} ∈ T.triangulation.faces := by
  obtain ⟨x, y, ⟨hx, -⟩, hpos⟩ := h
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  exact T.triangulation.down_closed s hs _
    (fun v hv => by_contra fun hvs => (hpos v hv).ne' (hxs.2 v hvs)) (Finset.insert_nonempty _ _)

/-- A map of the vertices keeps the order along the discs as soon as it increases along the edges
of the circles. -/
theorem side_iff_of_lt {α : Type*} [LinearOrder α] {τ : Vertex T → α}
    (h : ∀ a b, T.OnCircles {a, b} → a < b → τ a < τ b) (j : ι)
    (d) (hd : d ∈ walk T.closure.toMap (T.closure.base.1 (Sum.inr j))) :
    d.1.2 < d.1.1 ↔ τ d.1.2 < τ d.1.1 := by
  have hc : T.OnCircles {d.1.1, d.1.2} := (onCircles_pair_iff d).2
    (Or.inl ⟨j, ((mem_walk_iff _ _ _).1 hd).trans (T.closure.base.2 _)⟩)
  refine ⟨h _ _ (by rwa [Finset.pair_comm]), fun hlt => ?_⟩
  rcases lt_or_gt_of_ne d.2.1 with h' | h'
  · exact absurd (h _ _ hc h') hlt.asymm
  · exact h'

/-- A relabelling carries the edges of the circles to such edges. -/
theorem onCircles_of_isRelabelling {σ : ι ≃ ι'} {τ : Vertex T ≃ Vertex U}
    (R : IsRelabelling T.closure U.closure τ σ) {a b : Vertex T} (hne : a ≠ b)
    (h : T.OnCircles {a, b}) : U.OnCircles {τ a, τ b} := by
  let d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart :=
    ⟨(a, b), hne, pair_mem_of_onCircles h⟩
  have hface : ∀ (d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart) j,
      T.closure.face d = Sum.inr j → U.closure.face (R.mapDart d) = Sum.inr (σ j) :=
    fun d j hj => by rw [← R.mapFaceFun_face, hj, R.mapFaceFun_inr]
  exact (onCircles_pair_iff (R.mapDart d)).2
    (((onCircles_pair_iff d).1 h).imp (fun ⟨j, hj⟩ => ⟨_, hface d j hj⟩)
      fun ⟨j, hj⟩ => ⟨_, hface d.swap j hj⟩)

/-- The marked vertex of a disc is at the marked point. -/
theorem isCirclePoint_marked (T : SurfaceTriangulation false S p) (a : ι) :
    T.IsCirclePoint (stdSimplex.vertex (T.marked a)) (p a) := by
  obtain ⟨z, hz, hze⟩ := (T.simplex_marked a).ge (mem_singleton _)
  have h : (stdSimplex.vertex (T.marked a) : stdSimplex ℝ (Vertex T)) = ⟨z.1, hz.1⟩ := by
    refine Subtype.ext (funext fun v => ?_)
    have h0 : ∀ w, w ≠ T.marked a → z.1 w = 0 := fun w hw => hz.2 w (by simpa using hw)
    have h1 : z.1 (T.marked a) = 1 := (Finset.sum_eq_single _ (fun w _ hw => h0 w hw)
      fun h => absurd (Finset.mem_univ _) h).symm.trans hz.1.2
    rcases eq_or_ne v (T.marked a) with rfl | hv
    · exact (by simp : _ = (1 : ℝ)).trans h1.symm
    · exact (by simp [hv] : _ = (0 : ℝ)).trans (h0 v hv).symm
  rw [h]
  exact ⟨z.2, hze⟩

end Circles

namespace IsCarried

variable {T : SurfaceTriangulation false S p} {U : SurfaceTriangulation false S' p'}
  {V : SurfaceTriangulation false S'' p''} {e : S.carrier → S'.carrier}
  {e' : S'.carrier → S''.carrier} {σ : ι ≃ ι'} {σ' : ι' ≃ ι''} {τ : Vertex T ≃ Vertex U}
  {τ' : Vertex U ≃ Vertex V}

/-- The order is kept along the edges of the circles. -/
theorem lt_of_onCircles (R : IsCarried T U e σ τ) {a b : Vertex T} (h : T.OnCircles {a, b})
    (hab : a < b) : τ a < τ b := by
  rcases (onCircles_pair_iff ⟨(b, a), hab.ne', by
    rw [Finset.pair_comm]; exact pair_mem_of_onCircles h⟩).1 (by rwa [Finset.pair_comm]) with
    ⟨j, hj⟩ | ⟨j, hj⟩
  · exact (R.side_iff j _ ((mem_walk_iff _ _ _).2 (hj.trans (T.closure.base.2 _).symm))).1 hab
  · have := (R.side_iff j _ ((mem_walk_iff _ _ _).2 (hj.trans (T.closure.base.2 _).symm))).not.1
      hab.not_gt
    exact (not_lt.1 this).lt_of_ne (τ.injective.ne hab.ne)

/-- A triangulation is carried to itself by the identity. -/
theorem refl (T : SurfaceTriangulation false S p) :
    IsCarried T T id (Equiv.refl ι) (Equiv.refl _) where
  relabelling := Pieces.Piece.isRelabelling_refl
  faces_iff s := by simp
  point y y' h := congrArg _ (Subtype.ext (funext h))
  side_iff _ _ _ := Iff.rfl

/-- Two maps in a row. -/
theorem trans (R : IsCarried T U e σ τ) (R' : IsCarried U V e' σ' τ') :
    IsCarried T V (e' ∘ e) (σ.trans σ') (τ.trans τ') where
  relabelling := R.relabelling.trans R'.relabelling
  faces_iff s := by
    rw [← R.faces_iff, ← R'.faces_iff, Finset.image_image]
    rfl
  point y y' h := by
    obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization τ.injective
      (fun s hs => (R.faces_iff s).2 hs) y
    have hzv : ∀ v, z.1 (τ v) = y.1 v := fun v =>
      (congrFun hz _).trans (τ.injective.extend_apply _ _ v)
    refine (R'.point z y' fun u => ?_).trans (congrArg e' (R.point y z hzv))
    obtain ⟨u, rfl⟩ := τ.surjective u
    exact (h u).trans (hzv u).symm
  side_iff := side_iff_of_lt fun _ _ hc hab =>
    R'.lt_of_onCircles (onCircles_of_isRelabelling R.relabelling hab.ne hc)
      (R.lt_of_onCircles hc hab)

/-- The map backwards. -/
theorem symm (R : IsCarried T U e σ τ) {e' : S'.carrier → S.carrier} (he : ∀ x, e' (e x) = x) :
    IsCarried U T e' σ.symm τ.symm where
  relabelling := R.relabelling.symm
  faces_iff s := by
    rw [← R.faces_iff, Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
  point y y' h := by
    rw [R.point y' y fun v => by rw [← h, τ.symm_apply_apply], he]
  side_iff := side_iff_of_lt fun a b hc hab => by
    refine lt_of_not_ge fun hle => hab.asymm ?_
    have := R.lt_of_onCircles (onCircles_of_isRelabelling R.relabelling.symm hab.ne'
      (by rwa [Finset.pair_comm])) (hle.lt_of_ne (τ.symm.injective.ne hab.ne'))
    rwa [τ.apply_symm_apply, τ.apply_symm_apply] at this

/-- A triangulation is carried by equal maps. -/
theorem congr (R : IsCarried T U e σ τ) {e' : S.carrier → S'.carrier} {σ' : ι ≃ ι'}
    (he : ∀ x, e' x = e x) (hσ : ∀ a, σ' a = σ a) : IsCarried T U e' σ' τ := by
  obtain rfl : e' = e := funext he
  obtain rfl : σ' = σ := Equiv.ext hσ
  exact R

/-- The point with the coordinates of a point. -/
theorem exists_point (R : IsCarried T U e σ τ) (y : stdSimplex ℝ (Vertex T))
    (hy : (y : Vertex T → ℝ) ∈ T.triangulation.complex.stdRealization) :
    ∃ hy' : (stdSimplex.map τ y : Vertex U → ℝ) ∈ U.triangulation.complex.stdRealization,
      U.triangulation.toHomeomorph ⟨_, hy'⟩ = e (T.triangulation.toHomeomorph ⟨_, hy⟩) :=
  ⟨TuraevViro.CobordismTriangulation.map_mem_stdRealization τ (fun s => (R.faces_iff s).2) y hy,
    R.point _ _ fun u => ShortProofs.TuraevViro.map_coordinate τ.injective y u⟩

end IsCarried

/-- **A triangulation is carried to one that cuts the circles in a given order**, when this order
is that of the triangulation along every edge of the circles. -/
theorem exists_isCarried (T : SurfaceTriangulation false S p)
    (h : S.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ S'.carrier)
    (ho : S.orientation.Preserves S'.orientation h) {ν : N.carrier → N'.carrier} (hν : Bijective ν)
    (hh : ∀ y, h (S.outCollar (⟨0, le_rfl⟩, y)) = S'.outCollar (⟨0, le_rfl⟩, ν y))
    (σ : ι ≃ ι') (hp : ∀ a, ν (p a) = p' (σ a))
    {S₁ : BordismB (BordismB.ClosedOrientedManifold.empty 1) N'}
    {T₁ : SurfaceTriangulation false S₁ p'}
    (hψ : Nonempty N.carrier → ∃ ψ : Vertex T → Vertex T₁,
      (∀ x y, T.IsCirclePoint x y → T₁.IsCirclePoint (stdSimplex.map ψ x) (ν y)) ∧
        ∀ a b, T.OnCircles {a, b} → a < b → ψ a < ψ b) :
    ∃ (U : SurfaceTriangulation false S' p') (τ : Vertex T ≃ Vertex U),
      IsCarried T U h σ τ ∧ U.AgreeOnCircles T₁ := by
  classical
  have hp' : ∀ a, h (S.outCollar (⟨0, le_rfl⟩, p a)) = S'.outCollar (⟨0, le_rfl⟩, p' (σ a)) :=
    fun a => (hh _).trans (by rw [hp])
  rcases isEmpty_or_nonempty N.carrier with hN | hN
  · obtain ⟨U, τ, hτ, hr, hf, hy, -⟩ := exists_carriedSurface T h ho σ hp'
    exact ⟨U, τ, ⟨hr, hf, hy, side_iff_of_lt fun _ _ _ hab => hτ hab⟩,
      fun ⟨y⟩ => isEmptyElim (hν.2 y).choose⟩
  obtain ⟨ψ, hψ, hlt⟩ := hψ hN
  have hinj : ∀ a b, T.OnCircles {a} → T.OnCircles {b} → ψ a = ψ b → a = b := by
    intro a b ha hb hab
    obtain ⟨y, hy⟩ := ShortProofs.TuraevViro.exists_isCirclePoint_vertex ha
    obtain ⟨z, hz⟩ := ShortProofs.TuraevViro.exists_isCirclePoint_vertex hb
    have hy' := hψ _ _ hy
    have hz' := hψ _ _ hz
    rw [stdSimplex.map_vertex] at hy' hz'
    rw [hab] at hy'
    obtain rfl := hν.1 (ShortProofs.TuraevViro.eq_of_isCirclePoint hy' hz')
    exact stdSimplex.vertex_injective (hy.unique hz)
  let key : Vertex T → ℕ ×ₗ ℕ := fun v =>
    if T.OnCircles {v} then toLex (0, (ψ v : ℕ)) else toLex (1, (v : ℕ))
  have hkey : Injective key := by
    intro a b hab
    by_cases ha : T.OnCircles {a} <;> by_cases hb : T.OnCircles {b} <;>
      simp only [key, ha, hb, if_true, if_false] at hab
    · exact hinj a b ha hb (Fin.ext (Prod.ext_iff.1 (toLex.injective hab)).2)
    · exact absurd (Prod.ext_iff.1 (toLex.injective hab)).1 (by simp)
    · exact absurd (Prod.ext_iff.1 (toLex.injective hab)).1 (by simp)
    · exact Fin.ext (Prod.ext_iff.1 (toLex.injective hab)).2
  have hk : ∀ a b, T.OnCircles {a} → T.OnCircles {b} → ψ a < ψ b → key a < key b :=
    fun a b ha hb hab => by
      simp only [key, ha, hb, if_true]
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hab⟩)
  obtain ⟨U, τ, hτ, hr, hf, hy, -⟩ := exists_keyedSurface T h ho σ hp' hkey
  have hsub : ∀ {a b : Vertex T}, T.OnCircles {a, b} → T.OnCircles {a} ∧ T.OnCircles {b} :=
    fun ⟨x, y, hxy, hpos⟩ => ⟨hxy.onCircles_singleton (hpos _ (by simp)),
      hxy.onCircles_singleton (hpos _ (by simp))⟩
  refine ⟨U, τ, ⟨hr, hf, hy, side_iff_of_lt fun a b hc hab =>
    hτ _ _ (hk a b (hsub hc).1 (hsub hc).2 (hlt a b hc hab))⟩,
    fun _ => ⟨ψ ∘ τ.symm, fun a ha b hb hab => ?_, fun x y hx => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := τ.surjective a
    obtain ⟨b, rfl⟩ := τ.surjective b
    have hc : ∀ v, U.OnCircles {τ v} → T.OnCircles {v} := fun v hv =>
      (onCircles_carried_iff hh hf hy hν.2 {v}).1 (by rwa [Finset.image_singleton])
    rw [comp_apply, comp_apply, τ.symm_apply_apply, τ.symm_apply_apply]
    refine lt_of_not_ge fun hle => hab.asymm ?_
    exact hτ _ _ (hk b a (hc b hb) (hc a ha) (hle.lt_of_ne fun he =>
      hab.ne (congrArg τ (hinj a b (hc a ha) (hc b hb) he.symm))))
  · obtain ⟨y, rfl⟩ := hν.2 y
    obtain ⟨x₀, hx₀⟩ := T.exists_isCirclePoint y
    obtain rfl := (isCirclePoint_carried hh hf hy hx₀).unique hx
    rw [stdSimplex.map_comp_apply, comp_assoc, τ.symm_comp_self, comp_id]
    exact hψ _ _ hx₀

namespace IsCarried

variable {T : SurfaceTriangulation false S p} {U : SurfaceTriangulation false S' p'}
  {e : S.carrier → S'.carrier} {σ : ι ≃ ι'} {τ : Vertex T ≃ Vertex U} {ν : N.carrier → N'.carrier}
  (he : ∀ y, e (S.outCollar (⟨0, le_rfl⟩, y)) = S'.outCollar (⟨0, le_rfl⟩, ν y))

include he

/-- A triangulation without chords goes to one. -/
theorem isChordFree (R : IsCarried T U e σ τ) (hν : Surjective ν) (hT : T.IsChordFree) :
    U.IsChordFree :=
  isChordFree_carried he R.faces_iff R.point hν hT

/-- The marked points correspond. -/
theorem apply_point (R : IsCarried T U e σ τ) (a : ι) : ν (p a) = p' (σ a) := by
  have h := isCirclePoint_carried he R.faces_iff R.point (isCirclePoint_marked T a)
  have hm : τ (T.marked a) = U.marked (σ a) := by
    rw [← T.closure.vert_discBase, ← U.closure.vert_discBase, R.relabelling.discBase a]
  rw [stdSimplex.map_vertex, hm] at h
  exact ShortProofs.TuraevViro.eq_of_isCirclePoint h (isCirclePoint_marked U (σ a))

/-- **A triangulation that agrees on the circles is carried along**, to one that agrees on the
circles. -/
theorem exists_agree {S₁ : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
    {S₁' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N'} (R : IsCarried T U e σ τ)
    (hν : Bijective ν) {X : SurfaceTriangulation false S₁ p} (hX : X.AgreeOnCircles T)
    (h : S₁.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ S₁'.carrier)
    (ho : S₁.orientation.Preserves S₁'.orientation h)
    (hh : ∀ y, h (S₁.outCollar (⟨0, le_rfl⟩, y)) = S₁'.outCollar (⟨0, le_rfl⟩, ν y)) :
    ∃ (Y : SurfaceTriangulation false S₁' p') (τ' : Vertex X ≃ Vertex Y),
      IsCarried X Y h σ τ' ∧ Y.AgreeOnCircles U := by
  refine exists_isCarried X h ho hν hh σ (R.apply_point he) fun hN => ?_
  obtain ⟨φ, hφ⟩ := hX hN
  refine ⟨τ ∘ φ, fun x y hxy => ?_, fun a b hc hab => ?_⟩
  · rw [← stdSimplex.map_comp_apply]
    exact isCirclePoint_carried he R.faces_iff R.point (hφ.2 x y hxy)
  · obtain ⟨x, y, hxy, hpos⟩ := hc
    refine R.lt_of_onCircles ?_ (hφ.1 (hxy.onCircles_singleton (hpos _ (by simp)))
      (hxy.onCircles_singleton (hpos _ (by simp))) hab)
    simpa [Finset.image_insert] using hφ.onCircles_image ⟨x, y, hxy, hpos⟩

end IsCarried

/-- **Triangulations that follow one pattern agree on the circles after a renumbering.** -/
theorem Follows.exists_agree {S₁ : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
    {T : SurfaceTriangulation false S p} {T₁ : SurfaceTriangulation false S₁ p}
    {B : TriangulationB N.carrier} (h : Follows T B) (h₁ : Follows T₁ B) :
    ∃ (U : SurfaceTriangulation false S p) (τ : Vertex T ≃ Vertex U),
      IsCarried T U id (Equiv.refl ι) τ ∧ U.AgreeOnCircles T₁ := by
  obtain ⟨κ, hκ, hpt⟩ := h
  obtain ⟨κ₁, hκ₁, hpt₁⟩ := h₁
  have hinj : Injective κ := fun u w huw => by
    have hv : ∀ u, (⟨B.complex.vertex u, B.complex.realization_subset_stdSimplex
        (B.complex.vertex u).2⟩ : stdSimplex ℝ (Fin B.numVertices)) = stdSimplex.vertex u :=
      fun u => Subtype.ext (B.complex.coe_vertex u)
    have key := hpt (B.complex.vertex u)
    rw [hv, stdSimplex.map_vertex, huw, ← stdSimplex.map_vertex, ← hv] at key
    have h := B.toHomeomorph.injective
      (ShortProofs.TuraevViro.eq_of_isCirclePoint key (hpt (B.complex.vertex w)))
    exact stdSimplex.vertex_injective (S := ℝ) (by rw [← hv, ← hv, h])
  refine exists_isCarried T (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    bijective_id (fun _ => rfl) _ (fun _ => rfl) fun ⟨y⟩ => ?_
  have := T₁.nonempty_vertices y
  refine ⟨extend κ κ₁ fun _ => Classical.arbitrary _, fun x y hxy => ?_, fun a b hc hab => ?_⟩
  · obtain ⟨z, rfl⟩ := B.toHomeomorph.surjective y
    obtain rfl := hxy.unique (hpt z)
    rw [stdSimplex.map_comp_apply, extend_comp hinj]
    exact hpt₁ z
  · obtain ⟨x, y, hxy, hpos⟩ := hc
    obtain ⟨z, rfl⟩ := B.toHomeomorph.surjective y
    obtain rfl := hxy.unique (hpt z)
    obtain ⟨u, rfl, hu⟩ := SurfaceTriangulation.exists_pos_of_map_pos κ _ (hpos a (by simp))
    obtain ⟨w, rfl, hw⟩ := SurfaceTriangulation.exists_pos_of_map_pos κ _ (hpos b (by simp))
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 z.2
    have hmem : ∀ v, 0 < z.1 v → v ∈ s := fun v hv =>
      by_contra fun hvs => hv.ne' (hzs.2 v hvs)
    rw [hinj.extend_apply, hinj.extend_apply]
    exact hκ₁ s hs (hmem u hu) (hmem w hw) ((hκ s hs).lt_iff_lt (hmem u hu) (hmem w hw) |>.1 hab)

end ShortProofs.TuraevViroExtended.Vectors
