import Canon.Published5.RibbonIsotopy
import Canon.Published5.RibbonUnion
import Canon.RibbonGraph.Cylinder
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.JuxtaposeFunctor
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.Universal
import Canon.Lemmas.RibbonGraph.Surface.FigureEq
import Canon.Lemmas.RibbonGraph.Surface.Empty
import Canon.Lemmas.RibbonGraph.Surface.LevelMap
import Canon.Lemmas.RibbonGraph.Surface.StackSupport

/-!
# Tests for disjoint unions of ribbon diagrams over a surface

* Two diagrams have a disjoint union exactly when they have no point in common, and it is unique up
  to the numbers and the parameters of its ribbons and coupons.
* The disjoint union is commutative and associative, and the diagram without ribbons and coupons is
  its unit.
* Stacks, vertical ribbons and isotopies may be formed before or after disjoint unions.
* Over a cylinder the tensor product of diagrams is a disjoint union.
* Over a surface that consists of two disjoint open parts every diagram is a disjoint union, and
  disjoint unions over disjoint parts give a functor of skein categories.
-/

namespace Published5.RibbonUnionSanity

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace RibbonGraphB
open FurtherNotions.RibbonGraphB.SurfaceDiagram
open scoped ContDiff Manifold

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M}
  {A B D A' B' D' A'' B'' X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {F : SurfaceDiagram U A B} {G : SurfaceDiagram U A' B'} {H : SurfaceDiagram U X Y}

/-- Two diagrams over a surface have a disjoint union exactly when they have no point in common. -/
theorem exists_isRibbonUnion_iff (F : SurfaceDiagram U A B) (G : SurfaceDiagram U A' B') :
    (∃ (X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (H : SurfaceDiagram U X Y), IsRibbonUnion F G H) ↔
      Disjoint F.support G.support := by
  refine ⟨fun ⟨_, _, _, h⟩ => h.1, fun h => ?_⟩
  have key (top : Bool) : ∀ a ∈ (if top then B else A).pts, ∀ b ∈ (if top then B' else A').pts,
      a.1.proj ≠ b.1.proj := fun a ha b hb e =>
    disjoint_left.1 h (F.boundary_mem_support top a ha) (e ▸ G.boundary_mem_support top b hb)
  exact ⟨A.union A' (key false), B.union B' (key true), F.union G h rfl rfl, h, rfl, rfl,
    F.figure_union G h rfl rfl⟩

/-- Two disjoint unions of the same diagrams have the same bottom and the same top, and between
these the same ribbons and the same coupons. -/
theorem eq_of_isRibbonUnion {X' Y' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {H' : SurfaceDiagram U X' Y'}
    (h : IsRibbonUnion F G H) (h' : IsRibbonUnion F G H') :
    X = X' ∧ Y = Y' ∧ H.figure = H'.figure :=
  ⟨SurfaceBoundary.ext_pts (h.2.1.trans h'.2.1.symm),
    SurfaceBoundary.ext_pts (h.2.2.1.trans h'.2.2.1.symm), h.2.2.2.trans h'.2.2.2.symm⟩

/-- The order of the two diagrams does not matter for their disjoint union. -/
theorem isRibbonUnion_symm (h : IsRibbonUnion F G H) : IsRibbonUnion G F H :=
  ⟨h.1.symm, h.2.1.trans (union_comm _ _), h.2.2.1.trans (union_comm _ _),
    h.2.2.2.trans (sup_comm _ _)⟩

/-- The points of a disjoint union are the points of the two diagrams. -/
theorem support_eq (h : IsRibbonUnion F G H) : H.support = F.support ∪ G.support := by
  rw [H.support_eq_figure, F.support_eq_figure, G.support_eq_figure, h.2.2.2]
  simp only [Prod.fst_sup, Prod.snd_sup, sup_eq_union, image_union, biUnion_union]
  exact union_union_union_comm _ _ _ _

/-- The disjoint union of a diagram with the diagram without ribbons and coupons is the diagram. -/
theorem isRibbonUnion_empty (F : SurfaceDiagram U A B) :
    IsRibbonUnion F (SurfaceDiagram.empty (C := C) U) F := by
  refine ⟨?_, (union_empty _).symm, (union_empty _).symm, ?_⟩
  · rw [SurfaceDiagram.support_empty]
    exact disjoint_empty _
  · rw [SurfaceDiagram.figure_empty]
    exact (sup_bot_eq F.figure).symm

/-- A diagram with a ribbon or a coupon is not disjoint from itself, so it has no disjoint union
with itself. -/
theorem not_isRibbonUnion_self (hF : F.support.Nonempty) : ¬ IsRibbonUnion F F H :=
  fun h => hF.ne_empty (disjoint_self.1 h.1)

/-- Three diagrams may be united in either order. -/
theorem exists_isRibbonUnion_assoc {K : SurfaceDiagram U A'' B''} {D D' : SurfaceBoundary _ U C}
    {L : SurfaceDiagram U D D'} (h : IsRibbonUnion F G H) (h' : IsRibbonUnion H K L) :
    ∃ (P Q : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (N : SurfaceDiagram U P Q),
      IsRibbonUnion G K N ∧ IsRibbonUnion F N L := by
  have h1 := h'.1
  rw [support_eq h, disjoint_union_left] at h1
  obtain ⟨P, Q, N, hN⟩ := (exists_isRibbonUnion_iff G K).2 h1.2
  refine ⟨P, Q, N, hN, ?_, ?_, ?_, ?_⟩
  · rw [support_eq hN, disjoint_union_right]
    exact ⟨h.1, h1.1⟩
  · rw [h'.2.1, h.2.1, hN.2.1, union_assoc]
  · rw [h'.2.2.1, h.2.2.1, hN.2.2.1, union_assoc]
  · rw [h'.2.2.2, h.2.2.2, hN.2.2.2, sup_assoc]

/-- If the top of one diagram and the bottom of another have no position in common, then the first,
retracted to the lower half of the thickened surface, and the second, retracted to the upper half,
have no point in common. -/
theorem disjoint_halves {F : SurfaceDiagram U A B} {G : SurfaceDiagram U B' D'}
    (h : ∀ a ∈ B.pts, ∀ b ∈ B'.pts, a.1.proj ≠ b.1.proj) :
    Disjoint ((fun p : M × ℝ => (p.1, p.2 / 2)) '' F.support)
      ((fun p : M × ℝ => (p.1, (1 + p.2) / 2)) '' G.support) := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have hp2 := (F.snd_mem_Icc_of_mem_support hp).2
  have hq2 := (G.snd_mem_Icc_of_mem_support hq).1
  rcases F.mem_inside_or_mem_face hp with hp' | ⟨top, a, ha, rfl⟩
  · linarith [hp'.2.2]
  rcases G.mem_inside_or_mem_face hq with hq' | ⟨top', b, hb, rfl⟩
  · linarith [hq'.2.1]
  cases top <;> cases top'
  · norm_num [level] at e2
  · norm_num [level] at e2
  · exact h a ha b hb e1.symm
  · norm_num [level] at e2

/-- **Disjoint unions are stacked separately**: a stack of two disjoint unions, with the diagrams of
the one below those of the other, is the disjoint union of the two stacks. -/
theorem isRibbonUnion_of_isStack {F' : SurfaceDiagram U B D} {G' : SurfaceDiagram U B' D'}
    {H' : SurfaceDiagram U Y Z} {K : SurfaceDiagram U A D} {L : SurfaceDiagram U A' D'}
    {N : SurfaceDiagram U X Z} (h : IsRibbonUnion F G H) (h' : IsRibbonUnion F' G' H')
    (hK : F.IsStack F' K) (hL : G.IsStack G' L) (hN : H.IsStack H' N) : IsRibbonUnion K L N := by
  have hY : ∀ a ∈ B.pts, ∀ b ∈ B'.pts, a.1.proj ≠ b.1.proj := fun a ha b hb e =>
    disjoint_left.1 h.1 (F.boundary_mem_support true a ha) (e ▸ G.boundary_mem_support true b hb)
  refine ⟨?_, h.2.1, h'.2.2.1, ?_⟩
  · rw [hK.support_eq, hL.support_eq, disjoint_union_left, disjoint_union_right,
      disjoint_union_right]
    refine ⟨⟨(disjoint_image_iff fun p q e => ?_).2 h.1, disjoint_halves hY⟩,
      (disjoint_halves fun b hb a ha e => hY a ha b hb e.symm).symm,
      (disjoint_image_iff fun p q e => ?_).2 h'.1⟩
    · exact Prod.ext (Prod.mk.inj e).1 (by linarith [(Prod.mk.inj e).2])
    · exact Prod.ext (Prod.mk.inj e).1 (by linarith [(Prod.mk.inj e).2])
  · refine Prod.ext ?_ ?_
    · rw [Prod.fst_sup, hN.1, hK.1, hL.1, h.2.2.2, h'.2.2.2]
      simp only [SurfaceFigure.mapSpace, Prod.fst_sup, sup_eq_union, image_union]
      exact union_union_union_comm _ _ _ _
    · rw [Prod.snd_sup, hN.2, hK.2, hL.2, h.2.2.2, h'.2.2.2]
      simp only [SurfaceFigure.mapSpace, Prod.snd_sup, sup_eq_union, image_union]
      exact union_union_union_comm _ _ _ _

/-- The disjoint union of vertical ribbons over two objects consists of the vertical ribbons over
the union of the objects. -/
theorem isVertical_of_isRibbonUnion {F : SurfaceDiagram U A A} {G : SurfaceDiagram U A' A'}
    {H : SurfaceDiagram U X X} (h : IsRibbonUnion F G H) (hF : F.IsVertical) (hG : G.IsVertical) :
    H.IsVertical := by
  rw [SurfaceDiagram.IsVertical, h.2.2.2, hF, hG]
  refine Prod.ext ?_ (union_self _)
  ext z
  simp only [SurfaceBoundary.cylinder, h.2.1, Prod.fst_sup, sup_eq_union, mem_union, mem_ofPred_eq,
    or_and_right, exists_or]

/-- Diagrams over disjoint parts of a surface have a disjoint union. -/
theorem exists_isRibbonUnion_of_disjoint (F : SurfaceDiagram U A B) (G : SurfaceDiagram U A' B')
    {V W : Set M} (h : Disjoint V W) (hF : ∀ p ∈ F.support, p.1 ∈ V)
    (hG : ∀ p ∈ G.support, p.1 ∈ W) :
    ∃ (X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (H : SurfaceDiagram U X Y), IsRibbonUnion F G H :=
  (exists_isRibbonUnion_iff F G).2
    (disjoint_left.2 fun p hp hp' => disjoint_left.1 h (hF p hp) (hG p hp'))

/-- Two families of maps, joined to one family, may be composed with a map before or after this. -/
theorem addCases_comp {m n : ℕ} {P Q R : Type*} (f : Fin m → Q → R) (g : Fin n → Q → R)
    (a : P → Q) : (Fin.addCases (fun r s => f r (a s)) fun r s => g r (a s) : Fin (m + n) → P → R) =
      fun r s => (Fin.addCases f g r : Q → R) (a s) := by
  funext r
  refine Fin.addCases (fun r => ?_) (fun r => ?_) r <;> simp

/-- The disjoint unions of the diagrams of two isotopies form an isotopy, if the two diagrams have
no point in common at any time. -/
theorem isRibbonIsotopy_union {F : unitInterval → SurfaceDiagram U A B}
    {G : unitInterval → SurfaceDiagram U A' B'} (hF : IsRibbonIsotopy F) (hG : IsRibbonIsotopy G)
    (h : ∀ t, Disjoint (F t).support (G t).support) (hX : X.pts = A.pts ∪ A'.pts)
    (hY : Y.pts = B.pts ∪ B'.pts) : IsRibbonIsotopy fun t => (F t).union (G t) (h t) hX hY := by
  obtain ⟨Γ, x, γ, ν, κ, h1, h2, hF⟩ := hF
  obtain ⟨Γ', x', γ', ν', κ', h1', h2', hG⟩ := hG
  let P (g : ℝ × ℝ → M × ℝ) (n : ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ g (Icc 0 1 ×ˢ univ) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
        (fun p => (⟨(g p).1, ((n p).1, (n p).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M))
        (Icc 0 1 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun p => (n p).2.2) (Icc 0 1 ×ˢ univ)
  refine ⟨Γ.sum Γ', x.sum x', Fin.addCases γ γ', Fin.addCases ν ν', Fin.addCases κ κ',
    fun r => ?_, fun c => ?_, fun t => ?_⟩
  · refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · show P (Fin.addCases γ γ' (Fin.castAdd _ r)) (Fin.addCases ν ν' (Fin.castAdd _ r))
      rw [Fin.addCases_left, Fin.addCases_left]
      exact h1 r
    · show P (Fin.addCases γ γ' (Fin.natAdd _ r)) (Fin.addCases ν ν' (Fin.natAdd _ r))
      rw [Fin.addCases_right, Fin.addCases_right]
      exact h1' r
  · refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · simpa using h2 c
    · simpa using h2' c
  · -- the data of a union are made of the data of its parts
    let Q (d d' : Data C M) : Data C M := ⟨d.1.sum d'.1, d.2.1.sum d'.2.1,
      Fin.addCases d.2.2.1 d'.2.2.1, Fin.addCases d.2.2.2.1 d'.2.2.2.1,
      Fin.addCases d.2.2.2.2 d'.2.2.2.2⟩
    refine (congrArg₂ Q (hF t) (hG t)).trans ?_
    simp only [Q, addCases_comp]

/-- Over a cylinder `J × (0, 1)` the tensor product of two diagrams is the disjoint union of the
first, retracted into the half `s < 1 / 2`, and the second, retracted into the half `s > 1 / 2`. -/
theorem isRibbonUnion_iff_isTensor {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) (N × ℝ)]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ (N × ℝ)] [IsOrientedAtlas (N × ℝ)] {J : Opens N}
    {A B A' B' X Y X' Y' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C}
    {F : SurfaceDiagram (cylinderOpens J) A B} {G : SurfaceDiagram (cylinderOpens J) A' B'}
    {S : SurfaceDiagram (cylinderOpens J) X Y} {T : SurfaceDiagram (cylinderOpens J) X' Y'}
    {H : SurfaceDiagram (cylinderOpens J) (A.tensor A') (B.tensor B')}
    (hX : X.pts = (fun a => (fibreMove 0 (1 / 2) a.1, a.2)) '' A.pts)
    (hY : Y.pts = (fun a => (fibreMove 0 (1 / 2) a.1, a.2)) '' B.pts)
    (hX' : X'.pts = (fun a => (fibreMove (1 / 2) (1 / 2) a.1, a.2)) '' A'.pts)
    (hY' : Y'.pts = (fun a => (fibreMove (1 / 2) (1 / 2) a.1, a.2)) '' B'.pts)
    (hS : S.figure = F.figure.mapSpace (fibreSpace 0 (1 / 2)))
    (hT : T.figure = G.figure.mapSpace (fibreSpace (1 / 2) (1 / 2))) :
    IsRibbonUnion S T H ↔ F.IsTensor G H := by
  have h1 : S.support = fibreSpace 0 (1 / 2) '' F.support := by
    rw [S.support_eq_figure, F.support_eq_figure, hS, SurfaceFigure.points_mapSpace]
  have h2 : T.support = fibreSpace (1 / 2) (1 / 2) '' G.support := by
    rw [T.support_eq_figure, G.support_eq_figure, hT, SurfaceFigure.points_mapSpace]
  have h3 : Disjoint S.support T.support := by
    rw [h1, h2, disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have hp' : p.1.2 < 1 := (F.fst_mem_of_mem_support hp).2.2
    have hq' : 0 < q.1.2 := (G.fst_mem_of_mem_support hq).2.1
    have e' : 1 / 2 + 1 / 2 * q.1.2 = 0 + 1 / 2 * p.1.2 := congrArg (fun z => z.1.2) e
    linarith
  exact ⟨fun h => by rw [SurfaceDiagram.IsTensor, h.2.2.2, hS, hT], fun h =>
    ⟨h3, by rw [hX, hX']; rfl, by rw [hY, hY']; rfl, by rw [hS, hT]; exact h⟩⟩

/-- Over a surface that consists of two disjoint open parts, every diagram is the disjoint union of
a diagram over the one part and a diagram over the other. -/
theorem exists_isRibbonUnion_parts {V W : Opens M} (hV : V ≤ U) (hW : W ≤ U)
    (hVW : Disjoint (V : Set M) W) (hU : (U : Set M) ⊆ V ∪ W) (H : SurfaceDiagram U X Y) :
    ∃ (F : SurfaceDiagram V (X.part V) (Y.part V)) (G : SurfaceDiagram W (X.part W) (Y.part W)),
      IsRibbonUnion (F.inclusion hV) (G.inclusion hW) H := by
  have hsV : IsOpen ((U : Set M) \ V) := by
    rw [show (U : Set M) \ V = W from subset_antisymm (fun p hp => (hU hp.1).resolve_left hp.2)
      fun p hp => ⟨hW hp, fun h => disjoint_left.1 hVW h hp⟩]
    exact W.isOpen
  have hsW : IsOpen ((U : Set M) \ W) := by
    rw [show (U : Set M) \ W = V from subset_antisymm (fun p hp => (hU hp.1).resolve_right hp.2)
      fun p hp => ⟨hV hp, fun h => disjoint_left.1 hVW hp h⟩]
    exact V.isOpen
  have hp (P : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) : P.pts = (P.part V).pts ∪ (P.part W).pts :=
    subset_antisymm (fun a ha => (hU (P.mem_surface a ha)).imp (⟨ha, ·⟩) (⟨ha, ·⟩))
      (union_subset (fun _ ha => ha.1) fun _ ha => ha.1)
  refine ⟨H.part hsV, H.part hsW, SurfaceDiagram.disjoint_support_of_disjoint hVW _ _, hp X, hp Y,
    ?_⟩
  show H.figure = (H.part hsV).figure ⊔ (H.part hsW).figure
  rw [SurfaceDiagram.figure_part, SurfaceDiagram.figure_part]
  refine Prod.ext (Set.ext fun z => ⟨fun hz => ?_, fun hz => hz.elim (·.1) (·.1)⟩)
    (Set.ext fun w => ⟨fun hw => ?_, fun hw => hw.elim (·.1) (·.1)⟩)
  · exact (hU (H.fst_mem_of_mem_support (H.fst_mem_support hz))).imp (⟨hz, ·⟩) (⟨hz, ·⟩)
  · exact (hU (H.fst_mem_of_mem_support (H.square_mem_support hw
      ⟨0, by simp [unitSquare, Prod.le_def]⟩))).imp
      (fun h => ⟨hw, H.square_fst_mem hsV hw h⟩) fun h => ⟨hw, H.square_fst_mem hsW hw h⟩

/-- Over two disjoint open parts `V` and `W` of the surface `U`, disjoint unions of diagrams give
the functor from the product of the skein categories of `V` and `W` to the skein category of `U`. -/
theorem juxtapose_map_homMk_eq [T2Space M] (k : Type w) [CommRing k] [BraidedCategory C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
    {V W : Opens M} (hV : V ≤ U) (hW : W ≤ U) (hVW : Disjoint (V : Set M) W)
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C} {A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C}
    {F : SurfaceDiagram V A B} {G : SurfaceDiagram W A' B'}
    {H : SurfaceDiagram U (A.juxtapose hV hW hVW A') (B.juxtapose hV hW hVW B')}
    (h : IsRibbonUnion (F.inclusion hV) (G.inclusion hW) H) :
    (SkeinCat.juxtapose k θ hV hW hVW).map
        (Prod.mkHom (SkeinCat.homMk k θ F) (SkeinCat.homMk k θ G) :
          (SkeinCat.obj k θ A, SkeinCat.obj k θ A') ⟶ (SkeinCat.obj k θ B, SkeinCat.obj k θ B')) =
      SkeinCat.homMk k θ H :=
  (SkeinCat.juxtapose_map_homMk k θ hV hW hVW F G).trans (SkeinCat.homMk_eq_of_figure_eq k θ
    (h.2.2.2.trans (SurfaceDiagram.figure_juxtapose hV hW hVW F G).symm))

end Published5.RibbonUnionSanity
