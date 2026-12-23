import Canon.RibbonGraph.Surface.Boundary
import Canon.Lemmas.RibbonGraph.Surface.Boundary
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Card
import Mathlib.Topology.Separation.Basic

/-!
# Tests for boundaries of ribbon diagrams over a surface

Boundaries with no point, with one point, with two points, and over the plane with any number
of points; configurations that no boundary has (a point outside the surface, a point without
framing, two points at one position, infinitely many points); the consequences of the laws (the
points are isolated, the empty surface has only the empty boundary); the operations that the
category of ribbon diagrams uses (reversing directions, leaving out points, putting two
boundaries side by side, reading a boundary over a larger surface); the sets of points that are
boundaries over a whole manifold; the image of a boundary under an embedding of surfaces, with
the framings moved by the differential; and the square: the boundaries over the open square of
the plane are the boundaries over the square.
-/

namespace RibbonGraphB

namespace SurfaceBoundary

open Set Bundle TopologicalSpace
open scoped Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {C : Type u}

/-! ### Examples -/

/-- The empty set is a boundary over every surface: the unit object. -/
theorem exists_pts_eq_empty (U : Opens M) : ∃ A : SurfaceBoundary I U C, A.pts = ∅ :=
  ⟨⟨∅, finite_empty, by simp, by simp, by simp⟩, rfl⟩

/-- One framed, coloured, directed point of the surface is a boundary: a non-zero tangent
vector whose base point lies in the surface, with any colour and direction. -/
theorem exists_pts_eq_singleton (U : Opens M) (ξ : TangentBundle I M) (hU : ξ.proj ∈ U)
    (hξ : ξ.snd ≠ 0) (X : C) (ε : Bool) :
    ∃ A : SurfaceBoundary I U C, A.pts = {(ξ, X, ε)} := by
  refine ⟨⟨{(ξ, X, ε)}, finite_singleton _, ?_, ?_, ?_⟩, rfl⟩
  · rintro _ rfl
    exact hU
  · rintro _ rfl
    exact hξ
  · rintro _ rfl _ rfl _
    rfl

/-- Two framed, coloured, directed points of the surface at distinct positions form a
boundary. -/
theorem exists_pts_eq_pair (U : Opens M) (a b : TangentBundle I M × C × Bool)
    (ha : a.1.proj ∈ U) (hb : b.1.proj ∈ U) (ha' : a.1.snd ≠ 0) (hb' : b.1.snd ≠ 0)
    (hab : a.1.proj ≠ b.1.proj) : ∃ A : SurfaceBoundary I U C, A.pts = {a, b} := by
  refine ⟨⟨{a, b}, by simp, ?_, ?_, ?_⟩, rfl⟩
  · rintro x (rfl | rfl)
    · exact ha
    · exact hb
  · rintro x (rfl | rfl)
    · exact ha'
    · exact hb'
  · rintro x (rfl | rfl) y (rfl | rfl) h
    · rfl
    · exact absurd h hab
    · exact absurd h.symm hab
    · rfl

/-- Over the whole plane there are boundaries with any number of points, all of one colour. -/
theorem exists_ncard_eq (n : ℕ) (X : C) :
    ∃ A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C, A.pts.ncard = n := by
  let f : Fin n → TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool :=
    fun i => (⟨((i : ℝ), 0), ((1 : ℝ), (0 : ℝ))⟩, X, true)
  have hf : Function.Injective f := by
    intro i j h
    have h1 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) :=
      congrArg (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool => z.1.proj.1) h
    exact Fin.ext (Nat.cast_injective h1)
  refine ⟨⟨range f, finite_range f, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact Opens.mem_top _
  · rintro _ ⟨i, rfl⟩ h
    have h1 : (1 : ℝ) = 0 := congrArg Prod.fst h
    exact one_ne_zero h1
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    have h1 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := congrArg Prod.fst h
    rw [Fin.ext (Nat.cast_injective h1)]
  · change (range f).ncard = n
    rw [← image_univ, ncard_image_of_injective _ hf, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]

/-! ### Configurations that are not boundaries -/

/-- No boundary has a point whose framing is the zero vector, whatever its position, colour and
direction. -/
theorem zero_framing_notMem {U : Opens M} (A : SurfaceBoundary I U C) (x : M) (X : C)
    (ε : Bool) : ((⟨x, 0⟩ : TangentBundle I M), X, ε) ∉ A.pts :=
  fun h => A.framing_ne_zero _ h rfl

/-- No boundary has two points at one position: a position carries at most one framing, one
colour and one direction. -/
theorem injOn_position {U : Opens M} (A : SurfaceBoundary I U C) :
    InjOn (fun a : TangentBundle I M × C × Bool => a.1.proj) A.pts :=
  fun a ha b hb h => A.position_injective a ha b hb h

/-- No boundary over `U` has a point at a position outside `U`. -/
theorem notMem_of_proj_notMem {U : Opens M} (A : SurfaceBoundary I U C)
    (a : TangentBundle I M × C × Bool) (ha : a.1.proj ∉ U) : a ∉ A.pts :=
  fun h => ha (A.mem_surface a h)

/-- The empty surface has only the empty boundary. -/
theorem pts_eq_empty_of_bot (A : SurfaceBoundary I (⊥ : Opens M) C) : A.pts = ∅ := by
  ext a
  simp only [mem_empty_iff_false, iff_false]
  intro ha
  exact absurd (A.mem_surface a ha) (by simp)

/-- The points of a boundary are isolated: in a surface whose points are closed, each point of
a boundary has an open neighbourhood that contains the position of no other point of it. -/
theorem exists_separation [T1Space M] {U : Opens M} (A : SurfaceBoundary I U C)
    (a : TangentBundle I M × C × Bool) (ha : a ∈ A.pts) :
    ∃ V : Opens M, a.1.proj ∈ V ∧ ∀ b ∈ A.pts, b.1.proj ∈ V → b = a := by
  have hfin : ((fun b : TangentBundle I M × C × Bool => b.1.proj) '' (A.pts \ {a})).Finite :=
    (A.finite.subset sdiff_subset).image _
  refine ⟨⟨((fun b : TangentBundle I M × C × Bool => b.1.proj) '' (A.pts \ {a}))ᶜ,
    hfin.isClosed.isOpen_compl⟩, ?_, ?_⟩
  · rintro ⟨b, ⟨hb, hba⟩, h⟩
    exact hba (A.position_injective b hb a ha h)
  · intro b hb hbV
    by_contra hba
    exact hbV ⟨b, ⟨hb, hba⟩, rfl⟩

/-- A boundary over a non-empty open subset of the plane leaves some position free: its points
are finitely many. -/
theorem exists_position_notMem {U : Opens (ℝ × ℝ)} (hU : (U : Set (ℝ × ℝ)).Nonempty)
    (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    ∃ x ∈ U, ∀ a ∈ A.pts, a.1.proj ≠ x := by
  obtain ⟨y, hy⟩ := hU
  have hinf : (U : Set (ℝ × ℝ)).Infinite := infinite_of_mem_nhds y (U.isOpen.mem_nhds hy)
  have hfin : ((fun b : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool => b.1.proj) ''
      A.pts).Finite := A.finite.image _
  obtain ⟨x, hx, hxA⟩ := (hinf.sdiff hfin).nonempty
  exact ⟨x, hx, fun a ha h => hxA ⟨a, ha, h⟩⟩

/-! ### Operations on boundaries -/

/-- The directions of a boundary can be reversed: the dual object. -/
theorem exists_pts_flip {U : Opens M} (A : SurfaceBoundary I U C) :
    ∃ B : SurfaceBoundary I U C,
      B.pts = (fun a : TangentBundle I M × C × Bool => (a.1, a.2.1, !a.2.2)) '' A.pts := by
  refine ⟨⟨_, A.finite.image _, ?_, ?_, ?_⟩, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact A.mem_surface a ha
  · rintro _ ⟨a, ha, rfl⟩
    exact A.framing_ne_zero a ha
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [A.position_injective a ha b hb h]

/-- Some of the points of a boundary form a boundary. -/
theorem exists_pts_eq_of_subset {U : Opens M} (A : SurfaceBoundary I U C)
    (s : Set (TangentBundle I M × C × Bool)) (hs : s ⊆ A.pts) :
    ∃ B : SurfaceBoundary I U C, B.pts = s :=
  ⟨⟨s, A.finite.subset hs, fun a ha => A.mem_surface a (hs ha),
    fun a ha => A.framing_ne_zero a (hs ha),
    fun a ha b hb h => A.position_injective a (hs ha) b (hs hb) h⟩, rfl⟩

/-- Two boundaries over one surface that have no position in common form a boundary together:
the tensor product of two objects placed side by side. -/
theorem exists_pts_eq_union {U : Opens M} (A B : SurfaceBoundary I U C)
    (h : ∀ a ∈ A.pts, ∀ b ∈ B.pts, a.1.proj ≠ b.1.proj) :
    ∃ D : SurfaceBoundary I U C, D.pts = A.pts ∪ B.pts := by
  refine ⟨⟨A.pts ∪ B.pts, A.finite.union B.finite, ?_, ?_, ?_⟩, rfl⟩
  · rintro a (ha | ha)
    · exact A.mem_surface a ha
    · exact B.mem_surface a ha
  · rintro a (ha | ha)
    · exact A.framing_ne_zero a ha
    · exact B.framing_ne_zero a ha
  · rintro a (ha | ha) b (hb | hb) e
    · exact A.position_injective a ha b hb e
    · exact absurd e (h a ha b hb)
    · exact absurd e.symm (h b hb a ha)
    · exact B.position_injective a ha b hb e

/-- The points of a boundary over `U` form a boundary over an open subset `V` exactly when
their positions lie in `V`; so a boundary over a surface is a boundary over every larger
surface. -/
theorem exists_pts_eq_iff_forall_mem {U : Opens M} (A : SurfaceBoundary I U C) (V : Opens M) :
    (∃ B : SurfaceBoundary I V C, B.pts = A.pts) ↔ ∀ a ∈ A.pts, a.1.proj ∈ V := by
  constructor
  · rintro ⟨B, hB⟩ a ha
    exact B.mem_surface a (hB ▸ ha)
  · intro h
    exact ⟨⟨A.pts, A.finite, h, A.framing_ne_zero, A.position_injective⟩, rfl⟩

/-- An embedding of surfaces carries a boundary to a boundary, Remark 1.6 on objects. For a map
`f` into a second manifold that is injective on `U`, sends `U` into `V` and has an injective
differential at each point of `U`, the points of a boundary over `U`, each moved by `f` with its
framing moved by the differential of `f`, form a boundary over `V` with as many points. -/
theorem exists_pts_eq_image_tangentMap {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    {U : Opens M} (A : SurfaceBoundary I U C) (f : M → M') (V : Opens M')
    (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv I I f p)) :
    ∃ B : SurfaceBoundary I V C,
      B.pts = (fun a : TangentBundle I M × C × Bool => (tangentMap I I f a.1, a.2)) '' A.pts ∧
        B.pts.ncard = A.pts.ncard := by
  have hpos : ∀ a ∈ A.pts, ∀ b ∈ A.pts, f a.1.proj = f b.1.proj → a = b := fun a ha b hb h =>
    A.position_injective a ha b hb (hinj (A.mem_surface a ha) (A.mem_surface b hb) h)
  refine ⟨⟨_, A.finite.image _, ?_, ?_, ?_⟩, rfl, InjOn.ncard_image ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact hV _ (A.mem_surface a ha)
  · rintro _ ⟨a, ha, rfl⟩
    exact (map_ne_zero_iff _ (hd _ (A.mem_surface a ha))).2 (A.framing_ne_zero a ha)
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [hpos a ha b hb h]
  · intro a ha b hb h
    exact hpos a ha b hb (congrArg (fun z : TangentBundle I M' × C × Bool => z.1.proj) h)

/-! ### The whole surface and the square -/

/-- Over a whole manifold the boundaries are the finite sets of non-zero tangent vectors, with
colours and directions, at pairwise distinct base points. -/
theorem exists_pts_eq_iff_of_top (s : Set (TangentBundle I M × C × Bool)) :
    (∃ A : SurfaceBoundary I (⊤ : Opens M) C, A.pts = s) ↔
      s.Finite ∧ (∀ a ∈ s, a.1.snd ≠ 0) ∧
        InjOn (fun a : TangentBundle I M × C × Bool => a.1.proj) s := by
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A.finite, A.framing_ne_zero, fun a ha b hb h => A.position_injective a ha b hb h⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨s, h1, fun a _ => Opens.mem_top _, h2, fun a ha b hb h => h3 ha hb h⟩, rfl⟩

/-- A boundary over the open square of the plane gives a boundary over the square,
`RibbonGraphB.Boundary`, with the same points: positions, framing vectors, colours and
directions. -/
theorem exists_boundary_pts_eq (B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C) :
    ∃ A : Boundary C, ∀ (p v : ℝ × ℝ) (X : C) (ε : Bool),
      (p, v, X, ε) ∈ A.pts ↔ ((⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), X, ε) ∈ B.pts := by
  refine ⟨Boundary.surfaceEquiv.symm B, fun p v X ε => ?_⟩
  rw [← Boundary.mem_toSurface_pts]
  change _ ∈ (Boundary.surfaceEquiv (Boundary.surfaceEquiv.symm B)).pts ↔ _
  rw [Equiv.apply_symm_apply]

/-- Conversely a boundary over the square is a boundary over the open square of the plane, with
the same points. -/
theorem exists_pts_eq_of_boundary (A : Boundary C) :
    ∃ B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C, ∀ (p v : ℝ × ℝ) (X : C) (ε : Bool),
      ((⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), X, ε) ∈ B.pts ↔ (p, v, X, ε) ∈ A.pts :=
  ⟨A.toSurface, A.mem_toSurface_pts⟩

/-- The points of a boundary over the open square of the plane lie at positions with both
coordinates strictly between `0` and `1`. -/
theorem position_mem_Ioo (B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C)
    (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool) (ha : a ∈ B.pts) :
    0 < a.1.proj.1 ∧ a.1.proj.1 < 1 ∧ 0 < a.1.proj.2 ∧ a.1.proj.2 < 1 := by
  have h : a.1.proj ∈ openSquare := B.mem_surface a ha
  simp only [openSquare, mem_prod, mem_Ioo] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

end SurfaceBoundary

end RibbonGraphB
