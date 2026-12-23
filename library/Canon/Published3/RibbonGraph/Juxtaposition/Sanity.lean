/-
Tests of the juxtaposition of coloured ribbon graphs over the square.
-/
import Canon.Published3.RibbonGraph.Juxtaposition
import Canon.Lemmas.RibbonGraph.FigurePoints
import Canon.Lemmas.RibbonGraph.MonoidalStructure

/-!
# Tests of the juxtaposition of ribbon graphs

The first part computes the points of a juxtaposition of objects; for two points at the centre of
the square it gives the points `(1 / 2, 1 / 4)` and `(1 / 2, 3 / 4)`, and the order of the two
factors matters.  The second part computes the ribbons and the coupons of a juxtaposition of
ribbon graphs.  Any two ribbon graphs have a juxtaposition, it is unique up to isotopy, it is
vertical when both factors are, and it commutes with stacking; a coupon is no juxtaposition of two
empty graphs.  The last part links the notion to the monoidal structure of the category of ribbon
graphs. -/

namespace Published3.SquareRibbonSanity

open CategoryTheory MonoidalCategory Set RibbonGraphB SquareRibbon

universe w v u

section Objects

variable {C : Type u}

/-- The points of a juxtaposition: those of the first object with second coordinate and second
framing component halved, and those of the second object treated in the same way and moved into
the half `y > 1 / 2`. -/
theorem mem_juxtapose_pts (A B : Boundary C) (p v : ℝ × ℝ) (X : C) (d : Bool) :
    (p, v, X, d) ∈ (juxtapose A B).pts ↔
      ((p.1, 2 * p.2), (v.1, 2 * v.2), X, d) ∈ A.pts ∨
        ((p.1, 2 * p.2 - 1), (v.1, 2 * v.2), X, d) ∈ B.pts := by
  rw [juxtapose, Boundary.mem_tensor_pts_iff]
  refine or_congr ⟨?_, fun h => ⟨_, h, ?_⟩⟩ ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨⟨⟨x, y⟩, ⟨a, b⟩, Y, e⟩, ha, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simpa [mul_div_cancel₀] using ha
  · ext <;> simp
  · rintro ⟨⟨⟨x, y⟩, ⟨a, b⟩, Y, e⟩, hb, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simpa [mul_div_cancel₀] using hb
  · ext <;> simp

/-- The points of the first factor lie to the left of the line `y = 1 / 2` and those of the second
to its right. -/
theorem left_or_right (A B : Boundary C) {z : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (hz : z ∈ (juxtapose A B).pts) : z.1.2 < 1 / 2 ∨ 1 / 2 < z.1.2 := by
  obtain ⟨p, v, X, d⟩ := z
  rcases (mem_juxtapose_pts A B p v X d).1 hz with h | h
  · have := (A.mem_openSquare _ h).2.2
    exact Or.inl (by simp only at this; linarith)
  · have := (B.mem_openSquare _ h).2.1
    exact Or.inr (by simp only at this; linarith)

/-- The centre of the square. -/
theorem centre_mem : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSquare := by
  constructor <;> norm_num

/-- Two points at the centre of the square, of the colours `X` and `Y`, are juxtaposed to a point
of the colour `X` at `(1 / 2, 1 / 4)` and a point of the colour `Y` at `(1 / 2, 3 / 4)`, with the
same framing vectors as before. -/
theorem juxtapose_point_point (X Y : C) (d e : Bool) :
    (juxtapose (Boundary.point _ centre_mem X d) (Boundary.point _ centre_mem Y e)).pts =
      {((1 / 2, 1 / 4), (1, 0), X, d), ((1 / 2, 3 / 4), (1, 0), Y, e)} := by
  ext ⟨⟨x, y⟩, ⟨a, b⟩, Z, f⟩
  rw [mem_juxtapose_pts]
  simp only [Boundary.point, mem_singleton_iff, mem_insert_iff, Prod.mk.injEq]
  refine or_congr (and_congr (and_congr Iff.rfl ?_) (and_congr (and_congr Iff.rfl ?_) Iff.rfl))
    (and_congr (and_congr Iff.rfl ?_) (and_congr (and_congr Iff.rfl ?_) Iff.rfl)) <;>
    constructor <;> intro h <;> linarith

/-- The order of the factors matters: two points of different colours are juxtaposed in two
ways. -/
theorem juxtapose_ne {X Y : C} (h : X ≠ Y) (d e : Bool) :
    juxtapose (Boundary.point _ centre_mem X d) (Boundary.point _ centre_mem Y e) ≠
      juxtapose (Boundary.point _ centre_mem Y e) (Boundary.point _ centre_mem X d) := by
  intro h1
  have h2 : (((1 / 2 : ℝ), (1 / 4 : ℝ)), ((1 : ℝ), (0 : ℝ)), X, d) ∈
      (juxtapose (Boundary.point _ centre_mem Y e) (Boundary.point _ centre_mem X d)).pts := by
    rw [← h1, juxtapose_point_point]
    exact Or.inl rfl
  rw [juxtapose_point_point] at h2
  rcases h2 with h2 | h2
  · exact h (congrArg (fun z => z.2.2.1) h2)
  · have := congrArg (fun z => z.1.2) h2
    norm_num at this

/-- The juxtaposition of the empty object with itself is empty. -/
theorem juxtapose_empty_pts :
    (juxtapose (Boundary.empty : Boundary C) Boundary.empty).pts = ∅ :=
  eq_empty_of_forall_notMem fun ⟨p, v, X, d⟩ h => by
    rcases (mem_juxtapose_pts _ _ p v X d).1 h with h | h <;> exact h

end Objects

section Graphs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {A B A' B' : Boundary C}

/-- The ribbons of a juxtaposition `H` of `F` and `G`: the coloured points of `F`, with second
coordinate halved, and those of `G`, with second coordinate halved and moved by `1 / 2`; the
heights do not change. -/
theorem points_of_isJuxtaposition {F : Diagram A B} {G : Diagram A' B'}
    {H : Diagram (juxtapose A A') (juxtapose B B')} (h : IsJuxtaposition F G H) :
    H.figure.points =
      (fun w => ((w.1.1, w.1.2.1 / 2, w.1.2.2), w.2)) '' F.figure.points ∪
        (fun w => ((w.1.1, (1 + w.1.2.1) / 2, w.1.2.2), w.2)) '' G.figure.points := by
  have h' : H.figure = _ := h
  rw [h', Figure.points_sup, Figure.points_map, Figure.points_map]
  congr 1 <;> refine image_congr fun w _ => ?_ <;>
    simp only [Block.tube, Block.lHalf, Block.rHalf, Block.app_rect] <;>
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) rfl <;> ring

/-- The coupons of a juxtaposition are those of the two factors, squeezed into the two halves. -/
theorem coupons_of_isJuxtaposition {F : Diagram A B} {G : Diagram A' B'}
    {H : Diagram (juxtapose A A') (juxtapose B B')} (h : IsJuxtaposition F G H) :
    H.figure.2 =
      (fun w => (fun q => ((w.1 q).1, (w.1 q).2.1 / 2, (w.1 q).2.2), w.2)) '' F.figure.2 ∪
        (fun w => (fun q => ((w.1 q).1, (1 + (w.1 q).2.1) / 2, (w.1 q).2.2), w.2)) ''
          G.figure.2 := by
  have h' : H.figure = _ := h
  rw [h']
  show (F.figure.map _).2 ∪ (G.figure.map _).2 = _
  simp only [Figure.map]
  congr 1 <;> refine image_congr fun w _ => Prod.ext (funext fun q => ?_) rfl <;>
    simp only [Function.comp_apply, Block.tube, Block.lHalf, Block.rHalf, Block.app_rect] <;>
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ring

/-- Any two ribbon graphs have a juxtaposition. -/
theorem exists_isJuxtaposition (F : Diagram A B) (G : Diagram A' B') :
    ∃ H, IsJuxtaposition F G H :=
  F.exists_isTensor G

/-- Juxtapositions of isotopic ribbon graphs are isotopic; in particular two juxtapositions of the
same ribbon graphs are isotopic. -/
theorem isomorphic_of_isJuxtaposition {F F' : Diagram A B} {G G' : Diagram A' B'}
    (hF : F.Isomorphic F') (hG : G.Isomorphic G')
    {H H' : Diagram (juxtapose A A') (juxtapose B B')} (h : IsJuxtaposition F G H)
    (h' : IsJuxtaposition F' G' H') : H.Isomorphic H' :=
  Diagram.IsTensor.isomorphic_congr hF hG h h'

/-- Vertical ribbons next to vertical ribbons are vertical ribbons. -/
theorem isVertical_of_isJuxtaposition {E : Diagram A A} {E' : Diagram A' A'} (hE : E.IsVertical)
    (hE' : E'.IsVertical) {H : Diagram (juxtapose A A') (juxtapose A A')}
    (h : IsJuxtaposition E E' H) : H.IsVertical :=
  Diagram.IsTensor.isVertical hE hE' h

/-- Juxtaposition commutes with stacking. -/
theorem isStack_of_isJuxtaposition {D D' : Boundary C} {F : Diagram A B} {G : Diagram B D}
    {S : Diagram A D} {F' : Diagram A' B'} {G' : Diagram B' D'} {S' : Diagram A' D'}
    (h : F.IsStack G S) (h' : F'.IsStack G' S') {H : Diagram (juxtapose A A') (juxtapose B B')}
    {K : Diagram (juxtapose B B') (juxtapose D D')}
    {L : Diagram (juxtapose A A') (juxtapose D D')} (hF : IsJuxtaposition F F' H)
    (hG : IsJuxtaposition G G' K) (hS : IsJuxtaposition S S' L) : H.IsStack K L :=
  Diagram.IsTensor.isStack h h' hF hG hS

/-- A single coupon is no juxtaposition of two empty graphs. -/
theorem not_isJuxtaposition_floating :
    ¬ IsJuxtaposition (Diagram.void rfl rfl : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (Diagram.void rfl rfl : Diagram (Boundary.empty : Boundary C) Boundary.empty)
      (Diagram.floating juxtapose_empty_pts juxtapose_empty_pts (𝟙 (𝟙_ C))) := by
  have hv : (Diagram.void rfl rfl :
      Diagram (Boundary.empty : Boundary C) Boundary.empty).figure.2 = ∅ :=
    congrArg Prod.snd (Diagram.void_figure _ _)
  intro h
  have h1 := coupons_of_isJuxtaposition h
  rw [hv, image_empty, image_empty, union_empty, Diagram.floating_figure] at h1
  exact singleton_ne_empty _ h1

end Graphs

section MonoidalStructure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {k : Type w} [CommRing k]

/-- In the category of ribbon graphs over the square, with its monoidal structure, the tensor
product of two objects is their juxtaposition. -/
theorem tensorObj_eq [M : MonoidalCategory (RibbonCat k C)]
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M) (A B : RibbonCat k C) :
    A ⊗ B = juxtapose A B :=
  h.1 A B

/-- In the category of ribbon graphs over the square, with its monoidal structure, the tensor
product of the morphisms of two ribbon graphs is the morphism of every juxtaposition of them. -/
theorem tensorHom_eq (A B A' B' : Boundary C) {F : Diagram A B} {G : Diagram A' B'}
    {H : Diagram (juxtapose A A') (juxtapose B B')} (h : IsJuxtaposition F G H) :
    letI := RibbonCat.monoidalCategory k C
    F.hom k ⊗ₘ G.hom k = H.hom k :=
  RibbonCat.tensorHom_toHom k h

end MonoidalStructure

end Published3.SquareRibbonSanity
