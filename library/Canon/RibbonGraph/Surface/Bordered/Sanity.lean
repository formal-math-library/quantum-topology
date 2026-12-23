import Canon.RibbonGraph.Surface.Bordered
import Canon.Lemmas.ComplementaryLemmas.RibbonGraph.Bordered
import Canon.Lemmas.ComplementaryLemmas.RibbonGraph.WithoutCoupons
import Canon.Lemmas.FurtherNotions.BorderedSurface.Disc
import Canon.Lemmas.RibbonGraph.DumbbellSlide
import Canon.RibbonGraph.Isotopy.Sanity
import Canon.Lemmas.RibbonGraph.Surface.Empty
import Canon.Lemmas.RibbonGraph.Surface.PlaneStacks
import Canon.Lemmas.RibbonGraph.Isotopies
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic
import Canon.Lemmas.FurtherNotions.BorderedSurface.Equivalence
import Canon.Lemmas.RibbonGraph.Surface.Bordered
import Canon.Lemmas.RibbonGraph.Surface.BorderedSquare

/-!
# Tests for the ribbon diagrams of a surface with boundary

* Over a Hausdorff surface without boundary two diagrams are isomorphic exactly when motions of
  space and smooth families of diagrams join them, and the category is that of
  `Published3.RibbonIsotopyCat`; a surface with compact boundary, as the closed disc, has the
  category of its interior.
* An isotopy moves, over the surface, only the inside of a ball, and its stages stay over the
  surface; it keeps colours and the number of coupons. The parameters of coupons do not matter.
* Over the open square the notion is the deformation of diagrams over the square. Two coupons joined
  by a ribbon are isomorphic to the same coupons bent and moved sideways, though no motion of space
  joins these; a full twist cannot be undone.
* The category of the closed annulus.
* In a closed half plane a coupon lying over the boundary is pushed off it by an isotopy and
  cannot be removed; in the closed square the vertical ribbon over a point of the boundary is
  the identity of that point.
* The three relations of the category, its objects, the span of single diagrams over the plane
  and the universal property.
-/

namespace RibbonGraphB

namespace BorderedSanity

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace FurtherNotions FurtherNotions.CouponTurn
open FurtherNotions.RibbonGraphB.SurfaceDiagram
open Published3 (RibbonIsotopyCat)
open scoped _root_.ContDiff Manifold Topology

universe w v u

noncomputable section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {S : Set M}

/-- Isomorphism of diagrams of a surface is an equivalence relation. -/
theorem isomorphic_equivalence {X Y : BoundaryIn S C} :
    Equivalence (DiagramIn.Isomorphic (X := X) (Y := Y)) :=
  Relation.EqvGen.is_equivalence _

/-- **Surfaces without boundary.** For a Hausdorff surface without boundary, taken whole, two diagrams
are isomorphic exactly when motions of space and smooth families of diagrams join them. -/
theorem isomorphic_univ_iff [T2Space M] {X Y : BoundaryIn (univ : Set M) C} {T T' : DiagramIn X Y} :
    T.Isomorphic T' ↔
      Relation.EqvGen (fun F G => F.Isomorphic G ∨ IsDeformationStep F G) T.1 T'.1 :=
  ComplementaryLemmas.isomorphic_toIn_iff (U := ⊤)

/-- Diagrams over an open set inside the surface that are joined by a motion of space or a smooth
family of diagrams are isomorphic in the surface. -/
theorem isomorphic_of_open [T2Space M] {U : Opens M} (h : (U : Set M) ⊆ S)
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {F G : SurfaceDiagram U A B}
    (hF : F.Isomorphic G ∨ IsDeformationStep F G) :
    DiagramIn.Isomorphic (F.toIn h) (G.toIn h) :=
  hF.elim (fun r => r.toIn h) (ComplementaryLemmas.isomorphic_toIn_of_isDeformationStep h)

omit [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- A set in the interior of a ball over the surface lies over the surface in a compact set. -/
theorem exists_isCompact_of_isInBall {W : Set (M × ℝ)} (h : DiagramIn.IsInBall S W) :
    S.Nonempty ∧ ∃ B : Set (M × ℝ), IsCompact B ∧ B ⊆ closure S ×ˢ Icc (0 : ℝ) 1 ∧
      W ∩ closure S ×ˢ (univ : Set ℝ) ⊆ B := by
  obtain ⟨-, -, B, ⟨e⟩, hBS, hW⟩ := h
  have hc : CompactSpace B :=
    haveI : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    e.symm.compactSpace
  obtain ⟨p, hp⟩ : (B : Set (M × ℝ)).Nonempty := by
    have : Nonempty B := ⟨e.symm ⟨0, by simp⟩⟩
    exact Set.nonempty_coe_sort.1 this
  exact ⟨closure_nonempty_iff.1 ⟨p.1, (hBS hp).1⟩, B, isCompact_iff_compactSpace.2 hc, hBS, hW⟩

/-- An isotopy has room over the surface for its ball, and over the surface it moves nothing
outside that ball, a compact set. -/
theorem isIsotopy_ball {X Y : BoundaryIn S C} {H : ℝ → M × ℝ → M × ℝ} {T T' : DiagramIn X Y}
    (h : DiagramIn.IsIsotopy H T T') :
    S.Nonempty ∧ ∃ B : Set (M × ℝ), IsCompact B ∧ B ⊆ closure S ×ˢ Icc (0 : ℝ) 1 ∧
      ∀ t, ∀ q ∈ S ×ˢ (univ : Set ℝ), q ∉ B → H t q = q := by
  obtain ⟨-, -, ⟨W, hW, hfix⟩, -, -⟩ := h
  obtain ⟨hS, B, hB, hBS, hWB⟩ := exists_isCompact_of_isInBall hW
  exact ⟨hS, B, hB, hBS, fun t q hq hqB => hfix t q fun hq' =>
    hqB (hWB ⟨hq', subset_closure hq.1, hq.2⟩)⟩

/-- The points of a diagram, read off its data. -/
theorem support_eq_of_data {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {D : SurfaceDiagram U A B} {Γ : RibbonGraphB} {x : Γ.Colouring C}
    {γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ} {ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
    {κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ} {t : ℝ} (h : D.data = dataAt x γ ν κ t) :
    D.support = (⋃ r, (fun s => γ r (t, s)) '' Icc 0 1) ∪ ⋃ c, (fun q => κ c (t, q)) '' unitSquare := by
  rw [show D = ofData _ ⟨D, h⟩ from data_injective h]
  rfl

/-- A smooth family of diagrams that is an isotopy has room over the surface for its ball, and the
diagrams at its ends agree outside that ball, a compact set. -/
theorem isDeformation_ball {X Y : BoundaryIn S C} {T T' : DiagramIn X Y}
    (h : DiagramIn.IsDeformation T T') :
    S.Nonempty ∧ ∃ B : Set (M × ℝ), IsCompact B ∧ B ⊆ closure S ×ˢ Icc (0 : ℝ) 1 ∧
      T.1.support \ B = T'.1.support \ B := by
  obtain ⟨γ, ν, κ, -, -, h0, h1, W, hW, hfix⟩ := h
  obtain ⟨hS, B, hB, hBS, hWB⟩ := exists_isCompact_of_isInBall hW
  have hTB {D : DiagramIn X Y} {q : M × ℝ} (hq : q ∈ D.1.support) (hqB : q ∉ B) : q ∉ W :=
    fun hqW => hqB (hWB ⟨hqW, subset_closure (D.2 hq).1, trivial⟩)
  have e0 := support_eq_of_data h0
  have e1 := support_eq_of_data h1
  have h01 := hfix 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨hS, B, hB, hBS, Subset.antisymm ?_ ?_⟩
  · rintro q ⟨hq, hqB⟩
    refine ⟨?_, hqB⟩
    have hqW := hTB hq hqB
    rw [e0] at hq
    rw [e1]
    obtain hq | hq := hq
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hq
      exact .inl (mem_iUnion.2 ⟨r, s, hs, ((h01.1 r s hs).resolve_left fun h => hqW h.1).1⟩)
    · obtain ⟨c, y, hy, rfl⟩ := mem_iUnion.1 hq
      exact .inr (mem_iUnion.2 ⟨c, y, hy, (h01.2 c y hy).resolve_left fun h => hqW h.1⟩)
  · rintro q ⟨hq, hqB⟩
    refine ⟨?_, hqB⟩
    have hqW := hTB hq hqB
    rw [e1] at hq
    rw [e0]
    obtain hq | hq := hq
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hq
      exact .inl (mem_iUnion.2 ⟨r, s, hs, ((h01.1 r s hs).resolve_left fun h => hqW h.2).1.symm⟩)
    · obtain ⟨c, y, hy, rfl⟩ := mem_iUnion.1 hq
      exact .inr (mem_iUnion.2 ⟨c, y, hy, ((h01.2 c y hy).resolve_left fun h => hqW h.2).symm⟩)

/-- The stages of an isotopy stay over the surface. -/
theorem isIsotopy_stage_subset {X Y : BoundaryIn S C} {H : ℝ → M × ℝ → M × ℝ}
    {T T' : DiagramIn X Y} (h : DiagramIn.IsIsotopy H T T') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    H t '' T.1.support ⊆ S ×ˢ (univ : Set ℝ) :=
  h.image_subset ht

/-- The colours of the ribbons and of the coupons of a diagram, read off its data. -/
theorem colours_eq_data {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (D : SurfaceDiagram U A B) :
    (fun z => z.2.2.2) '' D.figure.1 = range D.data.2.1.ribbon ∧
      Prod.snd '' D.figure.2 = range fun c => Arrow.mk (D.data.2.1.coupon c) := by
  refine ⟨Subset.antisymm ?_ ?_, (range_comp _ _).symm⟩
  · rintro _ ⟨_, ⟨r, s, -, a, -, b, -, c, rfl⟩, rfl⟩
    exact mem_range_self r
  · rintro _ ⟨r, rfl⟩
    exact ⟨_, ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- An isotopy keeps the colours of the ribbons and of the coupons. -/
theorem colours_eq_of_isomorphic {X Y : BoundaryIn S C} {T T' : DiagramIn X Y}
    (h : T.Isomorphic T') :
    (fun z => z.2.2.2) '' T.1.figure.1 = (fun z => z.2.2.2) '' T'.1.figure.1 ∧
      Prod.snd '' T.1.figure.2 = Prod.snd '' T'.1.figure.2 := by
  induction h with
  | rel a b r =>
    obtain ⟨H, -, -, -, -, r⟩ | ⟨γ, ν, κ, -, -, h0, h1, -⟩ := r
    swap
    · rw [(colours_eq_data a.1).1, (colours_eq_data a.1).2, (colours_eq_data b.1).1,
        (colours_eq_data b.1).2, h0, h1]
      exact ⟨rfl, rfl⟩
    have h1 : b.1.figure.1 = (a.1.figure.mapSpace (H 1)).1 := (congrArg Prod.fst r :)
    rw [h1, ← image_snd_forgetParameters b.1.figure, r, image_snd_forgetParameters]
    simp only [SurfaceFigure.mapSpace, image_image]
    exact ⟨trivial, trivial⟩
  | refl a => exact ⟨rfl, rfl⟩
  | symm a b _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans a b c _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩

/-- Isomorphic diagrams have equally many coupons: an isotopy does not press two coupons onto one,
even if they have the same colour. -/
theorem coupons_eq_of_isomorphic {X Y : BoundaryIn S C} {T T' : DiagramIn X Y}
    (h : T.Isomorphic T') : T.1.graph.coupons = T'.1.graph.coupons := by
  have key {m n : ℕ} {f : Fin m → ℝ × ℝ → M × ℝ} {f' : Fin n → Set (M × ℝ)}
      (hf : ∀ c d, ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, f c q = f d q' → c = d)
      (h : ∀ c, ∃ c', f c '' unitSquare = f' c') : m ≤ n := by
    choose φ hφ using h
    have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
    have : Function.Injective φ := fun c d e => by
      obtain ⟨q, hq, hq'⟩ : f c (0, 0) ∈ f d '' unitSquare := by
        rw [hφ d, ← e, ← hφ c]
        exact mem_image_of_mem _ h0
      exact hf c d _ h0 _ hq hq'.symm
    simpa using Fintype.card_le_of_injective φ this
  have himg {f g : ℝ × ℝ → M × ℝ}
      (h : ∃ ρ, KeepsBases ρ ∧ unitSquare.domRestrict f = unitSquare.domRestrict g ∘ ρ) :
      g '' unitSquare = f '' unitSquare := by
    obtain ⟨ρ, -, e⟩ := h
    rw [← range_domRestrict, ← range_domRestrict, e, ρ.surjective.range_comp]
  induction h with
  | rel a b r =>
    obtain ⟨H, -, -, -, hinj, r⟩ | ⟨γ, ν, κ, -, -, -, h1, -⟩ := r
    swap
    · exact (congrArg (fun d => d.1.coupons) h1).symm
    have hr := Set.ext_iff.1 (congrArg Prod.snd r)
    have hid : KeepsBases (.refl unitSquare) := ⟨fun _ _ => Iff.rfl, fun _ _ _ _ _ h => h⟩
    refine le_antisymm (key (f := fun c => H 1 ∘ a.1.plaque c)
      (f' := fun c => b.1.plaque c '' unitSquare) (fun c d q hq q' hq' e => ?_) fun c => ?_)
      (key (f := b.1.plaque) (f' := fun c => (H 1 ∘ a.1.plaque c) '' unitSquare)
        (fun c d q hq q' hq' e => (b.1.plaque_injective c d q q' hq hq' e).1) fun c => ?_)
    · have h1 := (hinj 1 ⟨zero_le_one, le_rfl⟩).1
        (.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩))
        (.inr (mem_iUnion.2 ⟨d, mem_image_of_mem _ hq'⟩)) e
      exact (a.1.plaque_injective c d q q' hq hq' h1).1
    · obtain ⟨ρ, hρ, c', hc'⟩ := (hr (unitSquare.domRestrict (H 1 ∘ a.1.plaque c),
        Arrow.mk (a.1.colouring.coupon c))).2 ⟨.refl _, hid, _, mem_range_self c, rfl⟩
      exact ⟨c', himg ⟨ρ, hρ, congrArg Prod.fst hc'⟩⟩
    · obtain ⟨ρ, hρ, _, ⟨c', rfl⟩, hc'⟩ := (hr (unitSquare.domRestrict (b.1.plaque c),
        Arrow.mk (b.1.colouring.coupon c))).1 ⟨.refl _, hid, mem_range_self c⟩
      exact ⟨c', himg ⟨ρ, hρ, congrArg Prod.fst hc'⟩⟩
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- The parameters of coupons do not matter. Let every point of the surface be a limit of interior
points. If two diagrams have the same ribbons and the same coupons with the same colours, a coupon
counting as the same when the two squares have the same points and the same bases, run from left to
right, then the diagrams are isomorphic. -/
theorem isomorphic_of_isSameCoupon [T2Space M] (hS : S ⊆ closure (interior S))
    {X Y : BoundaryIn S C} {T T' : DiagramIn X Y} (h : T.1.figure.1 = T'.1.figure.1)
    (hc : ∀ w ∈ T.1.figure.2, ∃ w' ∈ T'.1.figure.2, w.2 = w'.2 ∧ IsSameCoupon w.1 w'.1)
    (hc' : ∀ w' ∈ T'.1.figure.2, ∃ w ∈ T.1.figure.2, w.2 = w'.2 ∧ IsSameCoupon w.1 w'.1) :
    T.Isomorphic T' :=
  BorderedSurface.isomorphic_of_forgetParameters_eq hS
    (forgetParameters_eq_iff_isSameCoupon.2 ⟨h, hc, hc'⟩)

variable (k : Type w) [CommRing k] {X Y Z : BoundaryIn S C}

/-- Isomorphic diagrams give one morphism. -/
theorem isomorphic_relation {T T' : DiagramIn X Y} (h : T.Isomorphic T') :
    T.toHom k = T'.toHom k :=
  RibbonCatIn.toHom_eq_of_isomorphic k h

/-- The composite of two diagrams is their stack, the first diagram below. -/
theorem stack_relation {F : DiagramIn X Y} {G : DiagramIn Y Z} {H : DiagramIn X Z}
    (h : SurfaceDiagram.IsStack F.1 G.1 H.1) : F.toHom k ≫ G.toHom k = H.toHom k :=
  RibbonCatIn.toHom_comp_toHom k h

/-- Every object, with points on the boundary or not, has a diagram of vertical ribbons in the
surface, and it is the identity. -/
theorem exists_vertical_eq_id (X : BoundaryIn S C) :
    ∃ E : DiagramIn X X, SurfaceDiagram.IsVertical E.1 ∧ E.toHom k = 𝟙 (RibbonCatIn.of k X) := by
  obtain ⟨E, hE⟩ := DiagramIn.exists_isVertical X
  exact ⟨E, hE, RibbonCatIn.toHom_eq_id k hE⟩

/-- The objects are the finite sets of framed points with positions in the surface. -/
theorem of_bijective : Function.Bijective (RibbonCatIn.of k (S := S) (C := C)) :=
  StackSystem.obj_bijective (S := inSystem S C)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- A single framed point anywhere in the surface, on its boundary or not, is an object other
than the empty one, so a surface with a point, however thin, has two objects at least. -/
theorem not_subsingleton_boundaryIn {p : M} (hp : p ∈ S) (V : C) :
    ¬ Subsingleton (BoundaryIn S C) := by
  intro h
  let ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M := ⟨p, ((1 : ℝ), (0 : ℝ))⟩
  let A : BoundaryIn S C :=
    ⟨SurfaceBoundary.single ⊤ ξ trivial (fun e => one_ne_zero (congrArg Prod.fst e : (1 : ℝ) = 0))
      V true, fun a ha => by
      cases (mem_singleton_iff.1 ha)
      exact hp⟩
  let B : BoundaryIn S C :=
    ⟨SurfaceBoundary.empty ⊤ C, fun _ ha => absurd ha (notMem_empty _)⟩
  have e : A.1.pts = B.1.pts := congrArg (fun X : BoundaryIn S C => X.1.pts) (h.allEq A B)
  exact notMem_empty (ξ, V, true) ((Set.ext_iff.1 e (ξ, V, true)).1 (mem_singleton _))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The position of every point of every object is in the surface. -/
theorem mem_of_mem_pts (X : BoundaryIn S C) (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool)
    (ha : a ∈ X.1.pts) : a.1.proj ∈ S :=
  X.2 a ha

/-- Over a non-zero ring no diagram gives the morphism zero. -/
theorem toHom_ne_zero [Nontrivial k] (T : DiagramIn X Y) : T.toHom k ≠ 0 :=
  Finsupp.single_ne_zero.2 one_ne_zero

/-- Values on diagrams that respect the three relations extend to a linear functor. -/
theorem exists_functor_map_toHom {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [Linear k 𝒟]
    (o : BoundaryIn S C → 𝒟) (c : ∀ {X Y : BoundaryIn S C}, DiagramIn X Y → (o X ⟶ o Y))
    (h_iso : ∀ {X Y : BoundaryIn S C} {T T' : DiagramIn X Y}, T.Isomorphic T' → c T = c T')
    (h_stack : ∀ {X B Y : BoundaryIn S C} {F : DiagramIn X B} {G : DiagramIn B Y}
      {H : DiagramIn X Y}, SurfaceDiagram.IsStack F.1 G.1 H.1 → c F ≫ c G = c H)
    (h_vert : ∀ {X : BoundaryIn S C} {E : DiagramIn X X},
      SurfaceDiagram.IsVertical E.1 → c E = 𝟙 (o X)) :
    ∃ (G : RibbonCatIn k S C ⥤ 𝒟) (_ : G.Additive) (_ : G.Linear k),
      ∀ {X Y : BoundaryIn S C} (T : DiagramIn X Y),
        Arrow.mk (G.map (T.toHom k)) = Arrow.mk (c T) := by
  refine ⟨freeLift k (StackSystem.lift (S := inSystem S C) o c h_iso h_stack h_vert),
    freeLift_additive k _, freeLift_linear k _, fun {X Y} T => ?_⟩
  exact congrArg (Arrow.mk (X := o X) (Y := o Y)) ((freeLift_map_embedding k _ _).trans
    (StackSystem.lift_map_homMk (S := inSystem S C) o c h_iso h_stack h_vert T))

/-- The isotopy classes of diagrams over an open set inside a Hausdorff surface map to the category of
the surface: the same diagrams, read in the surface. -/
theorem exists_functor_of_open [T2Space M] {U : Opens M} (h : (U : Set M) ⊆ S) :
    ∃ G : Free k (RibbonIsotopyCat U C) ⥤ RibbonCatIn k S C,
      ∀ {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U A B),
        Arrow.mk (G.map ((Free.embedding k _).map (RibbonIsotopyCat.mk T))) =
          Arrow.mk (DiagramIn.toHom k (T.toIn h)) :=
  ⟨freeFunctor k (ComplementaryLemmas.fromOpen h C), fun {A B} T => congrArg
    (Arrow.mk (X := RibbonCatIn.of k (A.toIn h)) (Y := RibbonCatIn.of k (B.toIn h)))
    (freeFunctor_map_embedding k (ComplementaryLemmas.fromOpen h C) (RibbonIsotopyCat.mk T))⟩

/-- Coupons are not lost in composites: over every surface a diagram with a coupon and one without
give different morphisms. The weight `0` for a coupon and `1` for none is multiplicative on
stacks. -/
theorem toHom_ne_of_coupon [Nontrivial k] {T T' : DiagramIn X Y}
    (h : ¬ T.1.figure.2.Nonempty) (h' : T'.1.figure.2.Nonempty) : T.toHom k ≠ T'.toHom k := by
  classical
  let w : ∀ {A B : BoundaryIn S C}, DiagramIn A B → ZMod 2 := fun D =>
    if D.1.figure.2.Nonempty then 0 else 1
  let c : ∀ {A B : BoundaryIn S C}, DiagramIn A B →
      (SingleObj.star (ZMod 2) ⟶ SingleObj.star (ZMod 2)) := fun D => w D
  have hiso : ∀ {A B : BoundaryIn S C} {D D' : DiagramIn A B}, D.Isomorphic D' → c D = c D' := by
    intro A B D D' r
    have e := (colours_eq_of_isomorphic r).2
    have : D.1.figure.2.Nonempty ↔ D'.1.figure.2.Nonempty := by
      rw [← image_nonempty (f := Prod.snd), e, image_nonempty]
    show w D = w D'
    simp only [w, this]
  have hstack : ∀ {A B D : BoundaryIn S C} {F : DiagramIn A B} {G : DiagramIn B D}
      {H : DiagramIn A D}, SurfaceDiagram.IsStack F.1 G.1 H.1 → c F ≫ c G = c H := by
    intro A B D F G H r
    show w G * w F = w H
    have key : H.1.figure.2.Nonempty ↔ F.1.figure.2.Nonempty ∨ G.1.figure.2.Nonempty := by
      rw [r.2, union_nonempty]
      exact or_congr image_nonempty image_nonempty
    by_cases hF : F.1.figure.2.Nonempty <;> by_cases hG : G.1.figure.2.Nonempty <;>
      simp [w, key, hF, hG]
  have hvert : ∀ {A : BoundaryIn S C} {E : DiagramIn A A},
      SurfaceDiagram.IsVertical E.1 → c E = 𝟙 _ := by
    intro A E r
    have : ¬ E.1.figure.2.Nonempty := by
      rw [show E.1.figure = _ from r]
      simp [SurfaceBoundary.cylinder]
    show w E = (1 : ZMod 2)
    simp only [w, this, if_false]
  intro e
  have e1 : (inSystem S C).homMk T = (inSystem S C).homMk T' :=
    Finsupp.single_left_injective (one_ne_zero (α := k)) e
  have e2 := congrArg (StackSystem.lift (S := inSystem S C) (fun _ => SingleObj.star (ZMod 2))
    c hiso hstack hvert).map e1
  rw [StackSystem.lift_map_homMk, StackSystem.lift_map_homMk] at e2
  have e2' : w T = w T' := e2
  have e3 : (1 : ZMod 2) = 0 := by simpa only [w, h, h', if_false, if_true] using e2'
  exact one_ne_zero e3

/-- **The category of a surface without boundary.** For a Hausdorff surface without boundary, taken
whole, the morphisms are the linear combinations of the isotopy classes of diagrams: a functor to
these is bijective on objects and on morphisms and sends the morphism of each diagram to its
class. -/
theorem exists_functor_univ [T2Space M] :
    ∃ G : RibbonCatIn k (univ : Set M) C ⥤ Free k (RibbonIsotopyCat (⊤ : Opens M) C),
      Function.Bijective G.obj ∧ (∀ P Q, Function.Bijective (G.map (X := P) (Y := Q))) ∧
      ∀ {X Y : BoundaryIn (univ : Set M) C} (T : DiagramIn X Y),
        Arrow.mk (G.map (T.toHom k)) =
          Arrow.mk ((Free.embedding k _).map (RibbonIsotopyCat.mk T.1)) := by
  let F : (inSystem (univ : Set M) C).Presented ⥤ RibbonIsotopyCat (⊤ : Opens M) C :=
    ComplementaryLemmas.toOpen (V := ⊤) Subset.rfl C
  let e : (inSystem (univ : Set M) C).Presented ≌ RibbonIsotopyCat (⊤ : Opens M) C :=
    CategoryTheory.Equivalence.mk F (ComplementaryLemmas.fromOpen (U := ⊤) Subset.rfl C)
      (eqToIso (ComplementaryLemmas.toOpen_fromOpen ⊤ C).1.symm)
      (eqToIso (ComplementaryLemmas.toOpen_fromOpen ⊤ C).2)
  have hF : ∀ a b, Function.Bijective (F.map (X := a) (Y := b)) := fun a b =>
    ⟨e.functor.map_injective, e.functor.map_surjective⟩
  refine ⟨freeFunctor k F, ⟨?_, ?_⟩, fun P Q => ?_, fun {X Y} T => ?_⟩
  · intro P Q h
    obtain ⟨X, rfl⟩ := (of_bijective k).2 P
    obtain ⟨Y, rfl⟩ := (of_bijective k).2 Q
    have h' : X.1 = Y.1 :=
      (StackSystem.obj_bijective (S := ComplementaryLemmas.isotopySystem (⊤ : Opens M) C)).1 h
    rw [Subtype.ext h']
  · intro P
    obtain ⟨X, rfl⟩ :=
      (StackSystem.obj_bijective (S := ComplementaryLemmas.isotopySystem (⊤ : Opens M) C)).2 P
    exact ⟨RibbonCatIn.of k ⟨X, fun _ _ => trivial⟩, rfl⟩
  · exact ⟨Finsupp.mapDomain_injective (hF P Q).1, Finsupp.mapDomain_surjective (hF P Q).2⟩
  · exact congrArg (Arrow.mk (X := Free.of k (RibbonIsotopyCat.of X.1))
      (Y := Free.of k (RibbonIsotopyCat.of Y.1)))
      (freeFunctor_map_embedding k F ((inSystem (univ : Set M) C).homMk T))

/-- **Surfaces with boundary.** Let the surface `S` with compact boundary be a subset of a Hausdorff
surface without boundary, which near each boundary point is a half-plane. Then its category is that
of its interior: a functor from the linear combinations of isotopy classes of diagrams over the
interior, which sends the class of each diagram to the morphism of the same diagram, is an
equivalence. -/
theorem exists_equivalence_interior [T2Space M] (hc : IsCompact (S \ interior S))
    (hS : ∀ p ∈ S \ interior S, ∃ χ : PlaneEmbedding M,
      (∀ q, χ.toFun q ∈ S ↔ 0 ≤ q.1) ∧ χ.toFun 0 = p) :
    ∃ F : Free k (RibbonIsotopyCat (Opens.interior S) C) ⥤ RibbonCatIn k S C, F.IsEquivalence ∧
      ∀ {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (Opens.interior S) C}
        (T : SurfaceDiagram (Opens.interior S) A B),
          Arrow.mk (F.map ((Free.embedding k _).map (RibbonIsotopyCat.mk T))) =
            Arrow.mk (DiagramIn.toHom k (T.toIn interior_subset)) := by
  have := ComplementaryLemmas.full_fromOpen (C := C) hS
  have := ComplementaryLemmas.essSurj_fromOpen (C := C) hS
  have := ComplementaryLemmas.faithful_fromOpen (C := C) hc hS
  have h : (freeFunctor k (ComplementaryLemmas.fromOpen (U := Opens.interior S) (S := S) interior_subset
    C)).IsEquivalence := { }
  exact ⟨freeFunctor k (ComplementaryLemmas.fromOpen interior_subset C), h, fun {A B} T => congrArg
    (Arrow.mk (X := RibbonCatIn.of k (A.toIn interior_subset))
      (Y := RibbonCatIn.of k (B.toIn interior_subset)))
    (freeFunctor_map_embedding k (ComplementaryLemmas.fromOpen interior_subset C)
      (RibbonIsotopyCat.mk T))⟩

end Surface

/-! ### Surfaces in the plane -/

/-- In every surface inside the plane composable diagrams have a stack, and so every morphism
is a linear combination of single diagrams. -/
theorem hom_mem_span_plane (k : Type w) [CommRing k] {S : Set (ℝ × ℝ)} {X Y : BoundaryIn S C}
    (f : RibbonCatIn.of k X ⟶ RibbonCatIn.of k Y) :
    f ∈ Submodule.span k (range fun T : DiagramIn X Y => T.toHom k) := by
  induction f using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | single p r =>
    obtain ⟨T, rfl⟩ := StackSystem.exists_eq_homMk (S := inSystem S C)
      (fun F G => DiagramIn.exists_isStack
        (fun F' G' => SurfaceDiagram.exists_isStack_top_plane F' G') F G)
      DiagramIn.exists_isVertical p
    have e : (Finsupp.single ((inSystem S C).homMk T) r :
        RibbonCatIn.of k X ⟶ RibbonCatIn.of k Y) = r • T.toHom k :=
      (Finsupp.smul_single_one ((inSystem S C).homMk T) r).symm
    rw [e]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨T, rfl⟩)

/-- The closed unit square. -/
def square : Set (ℝ × ℝ) := Icc 0 1

/-- A framed point on the left side of the square. -/
def sidePoint (V : C) : BoundaryIn square C :=
  ⟨SurfaceBoundary.single ⊤ (⟨(0, 1 / 2), ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
      trivial (fun e => one_ne_zero (congrArg Prod.fst e : (1 : ℝ) = 0)) V true,
    fun a ha => by
      cases (mem_singleton_iff.1 ha)
      simp only [square, mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one,
        Prod.snd_one]
      norm_num⟩

/-- In the closed square a point of the boundary is an object, and the vertical ribbon over it
is the identity. The point is outside the open square. -/
theorem side_point_identity (k : Type w) [CommRing k] (V : C) :
    (∃ E : DiagramIn (sidePoint V) (sidePoint V), SurfaceDiagram.IsVertical E.1 ∧
      E.toHom k = 𝟙 (RibbonCatIn.of k (sidePoint V))) ∧
      ∀ a ∈ (sidePoint V).1.pts, a.1.proj ∈ frontier square := by
  refine ⟨exists_vertical_eq_id k _, fun a ha => ?_⟩
  cases (mem_singleton_iff.1 ha)
  rw [square, show (Icc 0 1 : Set (ℝ × ℝ)) = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from
    (Icc_prod_Icc _ _ _ _).symm, frontier_prod_eq, closure_Icc, frontier_Icc zero_le_one]
  refine Or.inr ⟨Or.inl rfl, ?_⟩
  exact ⟨by norm_num, by norm_num⟩

/-- Over the open square, taken as a set, two diagrams are isomorphic exactly when they can be
deformed into each other through ribbon diagrams. -/
theorem isomorphic_openSquare_iff {A B : Boundary C} (F F' : Diagram A B) :
    DiagramIn.Isomorphic (F.toSurface.toIn (S := (openSquareOpens : Set (ℝ × ℝ))) Subset.rfl)
        (F'.toSurface.toIn Subset.rfl) ↔ F.IsDeformableTo F' :=
  ComplementaryLemmas.isomorphic_toIn_openSquare_iff

/-- The closed disc is a surface with compact boundary, so its category is that of the open disc. -/
theorem exists_equivalence_closedDisc (k : Type w) [CommRing k] :
    ∃ F : Free k (RibbonIsotopyCat (Opens.interior {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}) C) ⥤
      RibbonCatIn k {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} C, F.IsEquivalence :=
  (exists_equivalence_interior k BorderedSurface.isCompact_boundary_closedDisc
    fun _ => BorderedSurface.exists_isHalfPlane_closedDisc).imp fun _ h => h.1

/-- **Flat and bent coupons.** Two flat coupons joined by a ribbon are isomorphic to the same coupons
bent and moved sideways along the ends of the ribbon. -/
theorem isomorphic_dumbbell (ε : Bool) (x : (dumbbellGraph ε).Colouring C) :
    ∃ (X : BoundaryIn (openSquareOpens : Set (ℝ × ℝ)) C) (T T' : DiagramIn X X), X.1.pts = ∅ ∧
      T.Isomorphic T' ∧ T.1.figure = (Diagram.dumbbell (A := .empty) (B := .empty) rfl rfl ε
        x).toSurface.figure ∧ T'.1.figure = (Diagram.dumbbellSlide (A := .empty) (B := .empty) rfl
          rfl ε x (1 / 6) (by norm_num)).toSurface.figure :=
  ⟨_, _, _, image_empty _, (isomorphic_openSquare_iff _ _).2
    (Diagram.isDeformableTo_dumbbellSlide rfl rfl ε x), rfl, rfl⟩

/-- No motions of space join the flat coupons to the bent ones. -/
theorem not_eqvGen_isIsotopy_dumbbell (ε : Bool) (x : (dumbbellGraph ε).Colouring C) :
    ¬ Relation.EqvGen
      (fun D D' : Diagram (.empty : Boundary C) .empty => ∃ H, D.IsIsotopy H D')
      (Diagram.dumbbell (A := .empty) (B := .empty) rfl rfl ε x)
      (Diagram.dumbbellSlide (A := .empty) (B := .empty) rfl rfl ε x (1 / 6) (by norm_num)) := by
  apply Diagram.not_eqvGen_isIsotopy_dumbbellSlide

/-- The framing is kept: in the square a full twist of a vertical ribbon cannot be undone, although
the colours and the end points are those of the untwisted ribbon. -/
theorem not_isomorphic_fullTwist (V : C) (d : Bool) :
    ¬ DiagramIn.Isomorphic
      ((Diagram.fullTwist V d).toSurface.toIn (S := (openSquareOpens : Set (ℝ × ℝ))) Subset.rfl)
      ((Diagram.vertical (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) V d).toSurface.toIn
        Subset.rfl) := fun h =>
  IsotopySanity.not_isomorphic_fullTwist_vertical V d
    ((Diagram.isomorphic_toSurface_iff _ _).1 (Relation.EqvGen.rel _ _ (Or.inl
      (ComplementaryLemmas.isomorphic_of_isDeformableTo ((isomorphic_openSquare_iff _ _).1 h) rfl))))

/-- A deformation begins with the identity. A smooth map of the plane times the line that is fixed
outside a ball can carry the vertical ribbon over the centre of the square, injectively, onto the
ribbon with a full twist; but no deformation leads from the one to the other. -/
theorem not_isomorphic_twisted (V : C) (d : Bool) (X : BoundaryIn (openSquareOpens : Set (ℝ × ℝ)) C)
    (hX : X.1 = (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) V
      d).toSurface.inclusion le_top) (T T' : DiagramIn X X)
    (hT : T.1.figure = (Diagram.vertical (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) V
      d).toSurface.figure) (hT' : T'.1.figure = (Diagram.fullTwist V d).toSurface.figure) :
    ¬ T.Isomorphic T' := by
  obtain ⟨_, _⟩ := X
  cases hX
  have key {X Y : BoundaryIn (openSquareOpens : Set (ℝ × ℝ)) C} {D D' : DiagramIn X Y}
      (h : D.1.figure = D'.1.figure) : D.Isomorphic D' :=
    isomorphic_of_isSameCoupon (openSquareOpens.isOpen.interior_eq.ge.trans subset_closure)
      (congrArg Prod.fst h) (fun w hw => ⟨w, h ▸ hw, rfl, .refl _⟩)
      fun w hw => ⟨w, h ▸ hw, rfl, .refl _⟩
  exact fun h => not_isomorphic_fullTwist V d ((key hT'.symm).trans _ _ _
    ((h.symm).trans _ _ _ (key hT)))

/-- In the square, over a non-zero ring, two diagrams give one morphism exactly when finitely many
motions of space lead from the one to the other: the classes of diagrams are independent, neither
merged by stacking nor lost. -/
theorem toHom_eq_iff_openSquare (k : Type w) [CommRing k] [Nontrivial k] {A B : Boundary C}
    (F F' : Diagram A B) :
    DiagramIn.toHom k
        (F.toSurface.toIn (S := (openSquareOpens : Set (ℝ × ℝ))) Subset.rfl) =
      DiagramIn.toHom k (F'.toSurface.toIn Subset.rfl) ↔ F.IsDeformableTo F' := by
  refine ⟨fun h => Published3.Links.SquareClasses.mk_eq_mk_iff.1
    (congrArg (ComplementaryLemmas.toOpen (V := openSquareOpens) Subset.rfl C).map
      (Finsupp.single_left_injective (one_ne_zero (α := k)) h)), fun h =>
    RibbonCatIn.toHom_eq_of_isomorphic k ((isomorphic_openSquare_iff F F').2 h)⟩

/-- In the square, over a non-zero ring, a coupon is another morphism than the diagram with
nothing in it, and the ribbon with a full twist is not the identity. -/
theorem toHom_ne_square (k : Type w) [CommRing k] [Nontrivial k] (f : 𝟙_ C ⟶ 𝟙_ C)
    {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) (V : C) (d : Bool) :
    DiagramIn.toHom k ((Diagram.void hA hB : Diagram A B).toSurface.toIn
        (S := (openSquareOpens : Set (ℝ × ℝ))) Subset.rfl) ≠
      DiagramIn.toHom k ((Diagram.floating hA hB f).toSurface.toIn Subset.rfl) ∧
    DiagramIn.toHom k ((Diagram.fullTwist V d).toSurface.toIn
        (S := (openSquareOpens : Set (ℝ × ℝ))) Subset.rfl) ≠ 𝟙 _ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e2 := (colours_eq_of_isomorphic ((isomorphic_openSquare_iff _ _).2
      ((toHom_eq_iff_openSquare k _ _).1 h))).2
    change Prod.snd '' (Diagram.void hA hB : Diagram A B).toSurface.figure.2 =
      Prod.snd '' (Diagram.floating hA hB f : Diagram A B).toSurface.figure.2 at e2
    rw [Diagram.figure_toSurface, Diagram.figure_toSurface, Diagram.void_figure,
      Diagram.floating_figure] at e2
    simp [Figure.toSurface] at e2
  · exact not_isomorphic_fullTwist V d ((isomorphic_openSquare_iff _ _).2
      ((toHom_eq_iff_openSquare k _ _).1 (h.trans (RibbonCatIn.toHom_eq_id k
        (E := (Diagram.vertical (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) V
          d).toSurface.toIn Subset.rfl)
        ((Diagram.isVertical_toSurface_iff _).2
          (Diagram.vertical_isVertical _ _ _ _ _ _))).symm)))

/-- The closed annulus between the circles of radii `1` and `2`: the surface `C × [0, 1]` for a
circle `C`. -/
def closedAnnulus : Set (ℝ × ℝ) := {p | 1 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 4}

/-- Over the closed annulus composable diagrams have a stack in the annulus, every morphism is a
combination of diagrams, and a framed point of its inner circle is an object with vertical
ribbons as identity. -/
theorem closedAnnulus_category (k : Type w) [CommRing k] (V : C) :
    (∀ {X Y Z : BoundaryIn closedAnnulus C} (F : DiagramIn X Y) (G : DiagramIn Y Z),
      ∃ H : DiagramIn X Z, F.toHom k ≫ G.toHom k = H.toHom k) ∧
    (∀ {X Y : BoundaryIn closedAnnulus C} (f : RibbonCatIn.of k X ⟶ RibbonCatIn.of k Y),
      f ∈ Submodule.span k (range fun T : DiagramIn X Y => T.toHom k)) ∧
    ∃ X : BoundaryIn closedAnnulus C, (∃ a ∈ X.1.pts, a.1.proj = ((1 : ℝ), (0 : ℝ)) ∧ a.2.1 = V) ∧
      ∃ E : DiagramIn X X, E.toHom k = 𝟙 (RibbonCatIn.of k X) := by
  refine ⟨fun F G => ?_, fun f => hom_mem_span_plane k f, ?_⟩
  · obtain ⟨H, hH⟩ := DiagramIn.exists_isStack
      (fun F' G' => SurfaceDiagram.exists_isStack_top_plane F' G') F G
    exact ⟨H, RibbonCatIn.toHom_comp_toHom k hH⟩
  · let ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := ⟨(1, 0), ((0 : ℝ), (1 : ℝ))⟩
    let X : BoundaryIn closedAnnulus C :=
      ⟨SurfaceBoundary.single ⊤ ξ trivial (fun e => one_ne_zero (congrArg Prod.snd e : (1 : ℝ) = 0))
        V true, fun a ha => by
        cases (mem_singleton_iff.1 ha)
        norm_num [closedAnnulus, ξ]⟩
    obtain ⟨E, -, hE⟩ := exists_vertical_eq_id k X
    exact ⟨X, ⟨(ξ, V, true), mem_singleton _, rfl, rfl⟩, E, hE⟩

/-- The closed half plane to the right of the line `x = 1 / 2`. -/
def halfPlane : Set (ℝ × ℝ) := {p | 1 / 2 ≤ p.1}

/-- The object with no point. -/
def emptyIn (S : Set (ℝ × ℝ)) (C : Type u) : BoundaryIn S C :=
  ⟨SurfaceBoundary.empty ⊤ C, fun _ h => absurd h (notMem_empty _)⟩

/-- The diagram with nothing in it. -/
def voidIn (S : Set (ℝ × ℝ)) : DiagramIn (emptyIn S C) (emptyIn S C) :=
  ⟨SurfaceDiagram.empty ⊤, (SurfaceDiagram.support_empty ⊤).trans_subset (empty_subset _)⟩

/-- Over the plane, a diagram from nothing to nothing with the figure of a coupon. -/
theorem exists_coupon (f : 𝟙_ C ⟶ 𝟙_ C) (a : ℝ) (ha : a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    ∃ T : SurfaceDiagram (⊤ : Opens (ℝ × ℝ)) (SurfaceBoundary.empty ⊤ C)
        (SurfaceBoundary.empty ⊤ C),
      T.figure = (∅, {(fun q : unitSquare =>
        (((1 / 2 + a : ℝ), 1 / 4 + 1 / 2 * q.1.1), 1 / 3 + 1 / 3 * q.1.2), Arrow.mk f)}) := by
  obtain ⟨a1, a2⟩ := ha
  have ho : ((1 / 2 + a, 1 / 4, 1 / 3) : ℝ × ℝ × ℝ) ∈ openCube := by
    simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
    exact ⟨⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have ho' : ((1 / 2 + a, 1 / 4 + 1 / 2, 1 / 3 + 1 / 3) : ℝ × ℝ × ℝ) ∈ openCube := by
    simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
    exact ⟨⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have hE : (Boundary.empty : Boundary C).pts = ∅ := rfl
  let D : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
    Diagram.floatingAt hE hE (1 / 2 + a, 1 / 4, 1 / 3) ho ho' f
  have key : ∀ {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}
      (T : SurfaceDiagram ⊤ A B), A = SurfaceBoundary.empty ⊤ C → B = SurfaceBoundary.empty ⊤ C →
      ∃ T' : SurfaceDiagram (⊤ : Opens (ℝ × ℝ)) (SurfaceBoundary.empty ⊤ C)
        (SurfaceBoundary.empty ⊤ C), T'.figure = T.figure := by
    rintro A B T rfl rfl
    exact ⟨T, rfl⟩
  obtain ⟨T, hT⟩ := key (D.toSurface.inclusion le_top)
    (SurfaceBoundary.ext_pts (image_empty _)) (SurfaceBoundary.ext_pts (image_empty _))
  refine ⟨T, hT.trans ?_⟩
  change D.toSurface.figure = _
  rw [Diagram.figure_toSurface, Diagram.floatingAt_figure]
  simp only [Figure.toSurface, image_empty, image_singleton]
  rfl

/-- Translating the coupon over the line `x = 1 / 2` across a distance that varies with the
time, cut off by a bump, moves it through the diagrams of the translated coupons. -/
theorem exists_motion (f : 𝟙_ C ⟶ 𝟙_ C) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (h0 : g 0 = 0)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Icc (0 : ℝ) (1 / 10))
    (T : DiagramIn (emptyIn halfPlane C) (emptyIn halfPlane C))
    (hT : T.1.figure = (∅, {(fun q : unitSquare =>
      (((1 / 2 : ℝ), 1 / 4 + 1 / 2 * q.1.1), 1 / 3 + 1 / 3 * q.1.2), Arrow.mk f)})) :
    ∃ T' : DiagramIn (emptyIn halfPlane C) (emptyIn halfPlane C),
      (∃ H, DiagramIn.IsIsotopy H T T') ∧
        T'.1.figure = (∅, {(fun q : unitSquare =>
          (((1 / 2 + g 1 : ℝ), 1 / 4 + 1 / 2 * q.1.1), 1 / 3 + 1 / 3 * q.1.2), Arrow.mk f)}) := by
  let c : (ℝ × ℝ) × ℝ := ((1 / 2, 1 / 2), 1 / 2)
  let φ : ContDiffBump c := ⟨3 / 10, 2 / 5, by norm_num, by norm_num⟩
  let H : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun t p => p + (g t * φ p) • ((1, 0), 0)
  have hφ : ∀ x y : ℝ, x ∈ Icc (1 / 4 : ℝ) (3 / 4) → y ∈ Icc (1 / 4 : ℝ) (3 / 4) →
      φ (((1 / 2 : ℝ), x), y) = 1 := by
    intro x y hx hy
    apply φ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
      Real.dist_eq]
    simp only [c]
    refine max_le (max_le ?_ ?_) ?_ <;> rw [abs_le] <;>
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hmove : ∀ t, ∀ q : unitSquare,
      H t (((1 / 2 : ℝ), 1 / 4 + 1 / 2 * q.1.1), 1 / 3 + 1 / 3 * q.1.2) =
        (((1 / 2 + g t : ℝ), 1 / 4 + 1 / 2 * q.1.1), 1 / 3 + 1 / 3 * q.1.2) := by
    rintro t ⟨q, ⟨h1, h2⟩, h3, h4⟩
    simp only [H]
    rw [hφ _ _ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
    simp
  have hsupp : T.1.support = range fun q : unitSquare =>
      ((((1 / 2 : ℝ), 1 / 4 + 1 / 2 * q.1.1), 1 / 3 + 1 / 3 * q.1.2) : (ℝ × ℝ) × ℝ) := by
    rw [T.1.support_eq_figure, hT]
    simp
  have hstage : ∀ t ∈ Icc (0 : ℝ) 1, ∃ E : DiagramIn (emptyIn halfPlane C) (emptyIn halfPlane C),
      E.1.figure = (∅, {(fun q : unitSquare =>
        (((1 / 2 + g t : ℝ), 1 / 4 + 1 / 2 * q.1.1), 1 / 3 + 1 / 3 * q.1.2), Arrow.mk f)}) := by
    intro t ht
    obtain ⟨E, hE⟩ := exists_coupon f (g t)
      ⟨by linarith [(hmem t ht).1], by linarith [(hmem t ht).2]⟩
    refine ⟨⟨E, ?_⟩, hE⟩
    refine (E.support_eq_figure).trans_subset ?_
    rw [hE]
    simp only [image_empty, empty_union, mem_singleton_iff, iUnion_iUnion_eq_left]
    rintro _ ⟨q, rfl⟩
    exact ⟨show (1 / 2 : ℝ) ≤ 1 / 2 + g t by linarith [(hmem t ht).1], trivial⟩
  have himage : ∀ t, T.1.figure.mapSpace (H t) = (∅, {(fun q : unitSquare =>
      (((1 / 2 + g t : ℝ), 1 / 4 + 1 / 2 * q.1.1), 1 / 3 + 1 / 3 * q.1.2), Arrow.mk f)}) := by
    intro t
    rw [hT]
    simp only [SurfaceFigure.mapSpace, image_empty, image_singleton]
    exact Prod.ext rfl (congrArg singleton (Prod.ext (funext (hmove t)) rfl))
  obtain ⟨T', hT'⟩ := hstage 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨T', ⟨H, ?_, ?_, ⟨Metric.ball c (2 / 5), ⟨Metric.isOpen_ball, ?_,
    Icc ((1 / 2, 1 / 10), 1 / 10) ((9 / 10, 9 / 10), 9 / 10), ?_, ?_, ?_⟩, ?_⟩,
    fun t ht => ⟨?_, ?_⟩, ?_⟩, hT'⟩
  · refine contMDiff_plane_deformation_iff.2 ?_
    exact contDiff_snd.add (((hg.comp contDiff_fst).mul (φ.contDiff.comp contDiff_snd)).smul
      contDiff_const)
  · intro q
    simp [H, h0]
  · intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
      Real.dist_eq, abs_lt] at hp
    simp only [c] at hp
    exact ⟨trivial, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  · obtain ⟨e⟩ := isThreeBall_of_convex (K := Icc (1 / 2, 1 / 10, 1 / 10) (9 / 10, 9 / 10, 9 / 10))
      (convex_Icc _ _) isCompact_Icc ⟨(7 / 10, 1 / 2, 1 / 2), by
        rw [← Icc_prod_Icc, ← Icc_prod_Icc, interior_prod_eq, interior_prod_eq, interior_Icc,
          interior_Icc]
        norm_num⟩
    refine ⟨((Homeomorph.prodAssoc ℝ ℝ ℝ).subtype fun p => ?_).trans e⟩
    simp only [mem_Icc, Prod.le_def, Homeomorph.prodAssoc, Homeomorph.homeomorph_mk_coe,
      Equiv.prodAssoc_apply]
    tauto
  · rintro p ⟨⟨⟨h1, -⟩, h3⟩, ⟨-, -⟩, h4⟩
    exact ⟨subset_closure h1, (by norm_num : (0 : ℝ) ≤ 1 / 10).trans h3,
      h4.trans (by norm_num)⟩
  · rintro p ⟨hp, hp', -⟩
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq,
      Real.dist_eq, Real.dist_eq, abs_lt, abs_lt, abs_lt] at hp
    simp only [c] at hp
    have hclosed : IsClosed halfPlane := isClosed_le continuous_const continuous_fst
    rw [hclosed.closure_eq] at hp'
    simp only [halfPlane, mem_ofPred_eq] at hp'
    obtain ⟨⟨⟨_, h2⟩, h3, h4⟩, h5, h6⟩ := hp
    exact ⟨⟨⟨hp', by linarith⟩, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
  · intro t q hq
    have h : φ q = 0 := φ.zero_of_le_dist (by simpa [Metric.mem_ball] using hq)
    simp [H, h]
  · intro p hp p' hp' hpp'
    rw [hsupp] at hp hp'
    obtain ⟨q, rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hp'
    rw [hmove, hmove] at hpp'
    simp only [Prod.mk.injEq, true_and, add_right_inj] at hpp' ⊢
    exact hpp'
  · obtain ⟨E, hE⟩ := hstage t ht
    exact ⟨E, hE.trans (himage t).symm⟩
  · exact congrArg _ (hT'.trans (himage 1).symm)

/-- A coupon over the boundary line of a half plane can be pushed off it by a motion of space: it is
isomorphic to a coupon with another figure all of whose points are inside. -/
theorem isomorphic_push_off_boundary (f : 𝟙_ C ⟶ 𝟙_ C) :
    ∃ (X : BoundaryIn {p : ℝ × ℝ | 1 / 2 ≤ p.1} C) (T T' : DiagramIn X X),
      (∃ H, DiagramIn.IsIsotopy H T T') ∧ T.Isomorphic T' ∧ Arrow.mk f ∈ Prod.snd '' T.1.figure.2 ∧
      (∀ p ∈ T.1.support, p.1 ∈ frontier {p : ℝ × ℝ | 1 / 2 ≤ p.1}) ∧ T.1.support.Nonempty ∧
      (∀ p ∈ T'.1.support, p.1 ∈ interior {p : ℝ × ℝ | 1 / 2 ≤ p.1}) := by
  show ∃ (X : BoundaryIn halfPlane C) (T T' : DiagramIn X X),
      (∃ H, DiagramIn.IsIsotopy H T T') ∧ T.Isomorphic T' ∧ Arrow.mk f ∈ Prod.snd '' T.1.figure.2 ∧
      (∀ p ∈ T.1.support, p.1 ∈ frontier halfPlane) ∧ T.1.support.Nonempty ∧
      (∀ p ∈ T'.1.support, p.1 ∈ interior halfPlane)
  obtain ⟨T, hT⟩ := exists_coupon f 0 ⟨by norm_num, by norm_num⟩
  simp only [add_zero] at hT
  have hs : T.support ⊆ halfPlane ×ˢ (univ : Set ℝ) := by
    rw [T.support_eq_figure, hT]
    simp only [image_empty, empty_union, mem_singleton_iff, iUnion_iUnion_eq_left]
    rintro _ ⟨q, rfl⟩
    exact ⟨le_refl (1 / 2 : ℝ), trivial⟩
  obtain ⟨T', hH, hT'⟩ := exists_motion f (fun t => t / 10) (contDiff_id.div_const _) (by simp)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) ⟨T, hs⟩ hT
  have hi : interior halfPlane = {p : ℝ × ℝ | 1 / 2 < p.1} := by
    rw [show halfPlane = Ici (1 / 2 : ℝ) ×ˢ (univ : Set ℝ) by ext p; simp [halfPlane],
      interior_prod_eq, interior_Ici, interior_univ]
    ext p
    simp
  refine ⟨emptyIn halfPlane C, ⟨T, hs⟩, T', hH, .rel _ _ (.inl hH), ?_, ?_, ?_, ?_⟩
  · show Arrow.mk f ∈ Prod.snd '' T.figure.2
    rw [hT]
    simp
  · show ∀ p ∈ T.support, _
    rw [T.support_eq_figure, hT]
    simp only [image_empty, empty_union, mem_singleton_iff, iUnion_iUnion_eq_left]
    rintro _ ⟨q, rfl⟩
    refine ⟨subset_closure (le_refl (1 / 2 : ℝ)), ?_⟩
    rw [hi]
    exact lt_irrefl (1 / 2 : ℝ)
  · show T.support.Nonempty
    rw [T.support_eq_figure, hT]
    simp only [image_empty, empty_union, mem_singleton_iff, iUnion_iUnion_eq_left]
    exact ⟨_, mem_range_self ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩⟩
  · rw [T'.1.support_eq_figure, hT', hi]
    simp only [image_empty, empty_union, mem_singleton_iff, iUnion_iUnion_eq_left]
    rintro _ ⟨q, rfl⟩
    show (1 / 2 : ℝ) < 1 / 2 + 1 / 10
    norm_num

/-- A coupon is not isomorphic to nothing, in every surface in the plane. -/
theorem not_isomorphic_void {S : Set (ℝ × ℝ)} (f : 𝟙_ C ⟶ 𝟙_ C)
    {T : DiagramIn (emptyIn S C) (emptyIn S C)}
    (hT : Arrow.mk f ∈ Prod.snd '' T.1.figure.2) : ¬ (voidIn S).Isomorphic T := by
  intro h
  rw [← (colours_eq_of_isomorphic h).2] at hT
  change Arrow.mk f ∈ Prod.snd '' (SurfaceDiagram.empty (C := C) ⊤).figure.2 at hT
  rw [SurfaceDiagram.figure_empty] at hT
  simp at hT

end

end BorderedSanity

end RibbonGraphB
