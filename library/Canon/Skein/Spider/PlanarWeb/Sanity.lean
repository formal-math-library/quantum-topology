/-
Tests of planar webs given by local models and relations.
-/
import Canon.Skein.Spider.PlanarWeb
import Canon.Skein.Spider.CKMWeb
import Canon.Lemmas.WebCategory.Invariants
import Canon.Lemmas.WebCategory.LoopSide
import Canon.Lemmas.WebCategory.DiagEq
import Canon.Lemmas.WebCategory.FreeSpan
import Canon.Lemmas.WebCategory.StateSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests of planar webs

Two signatures, the isotopies in the category, and pairs of webs that a multiplicative weight of
the pieces tells apart.
-/

namespace Skein.PlanarWebCategory.Sanity

open CategoryTheory MonoidalCategory PresentedBicategory

universe u

open PlanarWebSignature

/-- Oriented strands with a source and a sink, each with three legs and without a distinguished
one. -/
def oriented : PlanarWebSignature where
  Colour := Bool
  Vertex := Bool
  dual c := !c
  dual_dual := Bool.not_not
  legs v := [v, v, v]
  turn v := v
  legs_turn v := by simp [List.rotate]
  turn_orbit v := .inl rfl

variable {K : Type u} [CommRing K] {S : PlanarWebSignature}

/-- A vertex without legs is its own turn. -/
theorem turn_of_no_legs (v : S.Vertex) (h : S.legs v = []) : S.turn v = v :=
  (S.turn_orbit v).resolve_right fun h' => h'.1 h

/-- A vertex with one leg is its own turn. -/
theorem turn_of_one_leg (v : S.Vertex) (c : S.Colour) (h : S.legs v = [c]) : S.turn v = v := by
  simpa [h] using S.turn_iterate v

/-- The turn moves the first leg to the last place. -/
theorem legs_turn_three (v : S.Vertex) (a b c : S.Colour) (h : S.legs v = [a, b, c]) :
    S.legs (S.turn v) = [b, c, a] := by
  rw [S.legs_turn, h]; rfl

/-- Some vertices are drawn symmetrically: three legs and no distinguished edge, as on p.12. -/
theorem exists_symmetric_vertex :
    ∃ (S : PlanarWebSignature) (v : S.Vertex), (S.legs v).length = 3 ∧ S.turn v = v :=
  ⟨oriented, true, rfl, rfl⟩

/-- A full turn of the oriented vertices, leg by leg. -/
theorem oriented_legs (v : oriented.Vertex) :
    oriented.legs v = [v, v, v] ∧ oriented.legs (oriented.turn v) = oriented.legs v :=
  ⟨rfl, rfl⟩

/-- The dual is injective, as a strand read backwards twice is the strand. -/
theorem dual_injective (S : PlanarWebSignature) : Function.Injective S.dual :=
  (Function.Involutive.injective S.dual_dual)

variable {rel : S.Relations K}

variable (rel) in
/-- A strand with a cup on its left. -/
def bendLeft (c : S.Colour) : (⟨[c]⟩ : PlanarWebCategory S rel) ⟶ ⟨[c]⟩ :=
  homMk (layer K [] (.cup c) [c] * layer K [c] (.cap (S.dual c)) [])
    (mul_mem_cells (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩)
      (ι_mem_cells ⟨rfl, rfl, by simp [Piece.dom, Piece.cod, S.dual_dual], rfl⟩))

variable (rel) in
/-- A strand with a cup on its right. -/
def bendRight (c : S.Colour) : (⟨[c]⟩ : PlanarWebCategory S rel) ⟶ ⟨[c]⟩ :=
  homMk (layer K [c] (.cup (S.dual c)) [] * layer K [] (.cap c) [c])
    (mul_mem_cells (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩)
      (ι_mem_cells ⟨rfl, rfl, by simp [Piece.dom, Piece.cod, S.dual_dual], rfl⟩))

variable (rel) in
/-- A vertex with its first leg bent over to the last place. -/
def bentVertex (v : S.Vertex) (c : S.Colour) (t : List S.Colour) (hv : S.legs v = c :: t) :
    (⟨[]⟩ : PlanarWebCategory S rel) ⟶ ⟨t ++ [c]⟩ :=
  homMk (layer K [] (.cup (S.dual c)) [] * layer K [S.dual c] (.vertex v) [c] *
      layer K [] (.cap (S.dual c)) (t ++ [c]))
    (mul_mem_cells (mul_mem_cells (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩)
      (ι_mem_cells ⟨rfl, rfl, by simp [Piece.dom, Piece.cod, S.dual_dual], rfl⟩))
      (ι_mem_cells ⟨rfl, rfl, by simp [Piece.dom, Piece.cod, hv, S.dual_dual], rfl⟩))

variable (rel) in
/-- The turned vertex with the legs in their new order. -/
def turnedVertex (v : S.Vertex) (c : S.Colour) (t : List S.Colour) (hv : S.legs v = c :: t) :
    (⟨[]⟩ : PlanarWebCategory S rel) ⟶ ⟨t ++ [c]⟩ :=
  homMk (layer K [] (.vertex (S.turn v)) [])
    (ι_mem_cells ⟨rfl, rfl, rfl,
      by simp [Piece.cod, S.legs_turn, hv, List.rotate_cons_succ]; rfl⟩)

/-- A strand that bends at a cup on its left is straight. -/
theorem zigzag_left (c : S.Colour) : bendLeft rel c = 𝟙 _ := by
  have hd : S.IsWeb [c] [c] [([], .cup c, [c]), ([c], .cap (S.dual c), [])] :=
    ⟨rfl, rfl, rfl, rfl, rfl, by simp [Piece.dom, Piece.cod, S.dual_dual], rfl⟩
  have h := homMk_eq_of_isotopyStep (K := K) (rel := rel) (s := ⟨[c]⟩) (t := ⟨[c]⟩)
    (d := ⟨_, hd⟩) (d' := ⟨[], rfl⟩)
    ⟨[], [], [c], [c], _, [], [], [], .zigzagLeft c, hd, rfl, rfl, rfl,
      by simp [whiskLayers], by simp [whiskLayers]⟩
  simp only [layerProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  exact h

/-- A strand that bends at a cup on its right is straight. -/
theorem zigzag_right (c : S.Colour) : bendRight rel c = 𝟙 _ := by
  have hd : S.IsWeb [c] [c] [([c], .cup (S.dual c), []), ([], .cap c, [c])] :=
    ⟨rfl, rfl, rfl, rfl, rfl, by simp [Piece.dom, Piece.cod, S.dual_dual], rfl⟩
  have h := homMk_eq_of_isotopyStep (K := K) (rel := rel) (s := ⟨[c]⟩) (t := ⟨[c]⟩)
    (d := ⟨_, hd⟩) (d' := ⟨[], rfl⟩)
    ⟨[], [], [c], [c], _, [], [], [], .zigzagRight c, hd, rfl, rfl, rfl,
      by simp [whiskLayers], by simp [whiskLayers]⟩
  simp only [layerProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  exact h

/-- A vertex with its first leg bent over to the last place is the turned vertex. -/
theorem turn_eq (v : S.Vertex) (c : S.Colour) (t : List S.Colour) (hv : S.legs v = c :: t) :
    bentVertex rel v c t hv = turnedVertex rel v c t hv := by
  have hd : S.IsWeb [] (t ++ [c])
      [([], .cup (S.dual c), []), ([S.dual c], .vertex v, [c]),
        ([], .cap (S.dual c), t ++ [c])] :=
    ⟨rfl, rfl, rfl, rfl, rfl, by simp [Piece.dom, Piece.cod, S.dual_dual], rfl, rfl,
      by simp [Piece.dom, Piece.cod, hv, S.dual_dual], rfl⟩
  have hd' : S.IsWeb [] (t ++ [c]) [([], .vertex (S.turn v), [])] :=
    ⟨rfl, rfl, rfl, by simp [Piece.cod, S.legs_turn, hv, List.rotate_cons_succ]; rfl⟩
  have h := homMk_eq_of_isotopyStep (K := K) (rel := rel) (s := ⟨[]⟩) (t := ⟨t ++ [c]⟩)
    (d := ⟨_, hd⟩) (d' := ⟨_, hd'⟩)
    ⟨[], [], [], t ++ [c], _, _, [], [], .turn v c t hv, hd, hd', rfl, by simp [isDiag_nil_iff],
      by simp [whiskLayers], by simp [whiskLayers]⟩
  simp only [layerProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    ← mul_assoc] at h
  exact h

/-- A member of the relations that is a combination of webs between their two words is zero. -/
theorem homMk_eq_zero_of_mem {s t : PlanarWebCategory S rel} {m : S.Diagram K}
    (hm : m ∈ webSpan K s.word t.word) (h : m ∈ rel s.word t.word) :
    (homMk m hm : s ⟶ t) = 0 :=
  Hom₂.mk_eq_mk_iff (hm' := Submodule.zero_mem _) |>.2 <| by
    rw [sub_zero]
    exact Submodule.subset_span ⟨[], [], s.word, t.word, m, 1, 1, .inl (.inr h), hm,
      one_mem_cells_of_eq () (by simp), one_mem_cells_of_eq () (by simp), by simp⟩

/-- A strand drawn beside a cup stands on the side of its factor in the tensor product. -/
theorem whiskerLeft_cup (a c : S.Colour) :
    ofColour rel a ◁ PlanarWebCategory.cup rel c =
      homMk (layer K [a] (.cup c) [])
        (ι_mem_cells ⟨rfl, rfl, by simp [Piece.dom, ofColour], rfl⟩) :=
  Hom₂.mk_congr (by simp [layer, ofColour])

/-- Stacking multiplies the combinations, the first morphism below, and the identity is the empty
web. -/
theorem comp_homMk {s t u : PlanarWebCategory S rel} {m n : S.Diagram K}
    (hm : m ∈ webSpan K s.word t.word) (hn : n ∈ webSpan K t.word u.word) :
    (homMk m hm : s ⟶ t) ≫ homMk n hn = homMk (m * n) (mul_mem_cells hm hn) ∧
      𝟙 s = homMk 1 (one_mem_cells () s.word) :=
  ⟨Hom₂.comp_mk _ _, rfl⟩

/-- Every morphism is a combination of webs, and two combinations give one morphism exactly when
their difference lies in the ideal of isotopy and the relations. -/
theorem exists_homMk_iff {s t : PlanarWebCategory S rel} (f : s ⟶ t) :
    (∃ m hm, homMk m hm = f) ∧
      ∀ (m n : S.Diagram K) (hm : m ∈ webSpan K s.word t.word) (hn : n ∈ webSpan K s.word t.word),
        (homMk m hm : s ⟶ t) = homMk n hn ↔
          m - n ∈ ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod (allRelations rel) ()
            s.word t.word := by
  refine ⟨?_, fun m n hm hn => Hom₂.mk_eq_mk_iff⟩
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  exact ⟨m, hm, rfl⟩

/-- Sums, differences and multiples of morphisms are those of the combinations. -/
theorem homMk_linear {s t : PlanarWebCategory S rel} {m n : S.Diagram K}
    (hm : m ∈ webSpan K s.word t.word) (hn : n ∈ webSpan K s.word t.word) (c : K) :
    (homMk m hm : s ⟶ t) + homMk n hn = homMk (m + n) (add_mem hm hn) ∧
      (homMk m hm : s ⟶ t) - homMk n hn = homMk (m - n) (sub_mem hm hn) ∧
        c • (homMk m hm : s ⟶ t) = homMk (c • m) (Submodule.smul_mem _ c hm) := by
  refine ⟨(Hom₂.mk_add hm hn).symm, ?_, (Hom₂.mk_smul c hm).symm⟩
  rw [sub_eq_iff_eq_add]
  exact (homMk_congr (sub_add_cancel m n).symm).trans (Hom₂.mk_add _ hn)

/-- Juxtaposition puts the strands of the left factor on the left, and the identifications of
the bracketings are identities. -/
theorem whisker_homMk (X : PlanarWebCategory S rel) {s t : PlanarWebCategory S rel}
    {m : S.Diagram K} (hm : m ∈ webSpan K s.word t.word) :
    X ◁ (homMk m hm : s ⟶ t) =
        homMk (whisk K X.word [] m) (whisk_left_mem_cells X.word hm) ∧
      (homMk m hm : s ⟶ t) ▷ X =
          homMk (whisk K [] X.word m) (by simpa using whisk_mem_cells (a := ()) [] X.word hm) ∧
        ∀ {Y Z : PlanarWebCategory S rel}, (X ⊗ Y).word = X.word ++ Y.word ∧
          (α_ X Y Z).hom = eqToHom (congrArg mk (List.append_assoc X.word Y.word Z.word)) :=
  ⟨rfl, rfl, fun {_ _} => ⟨rfl, rfl⟩⟩

/-- The identifications of a word with its products with the empty word are webs of parallel strands
alone, without a factor. -/
theorem unitors_homMk (X : PlanarWebCategory S rel) :
    (λ_ X).hom = homMk 1 (one_mem_cells_of_eq () (List.nil_append X.word)) ∧
      (ρ_ X).hom = homMk 1 (one_mem_cells_of_eq () (List.append_nil X.word)) :=
  ⟨eqToHom_eq_homMk (s := 𝟙_ _ ⊗ X) (t := X) (congrArg mk (List.nil_append X.word)),
    eqToHom_eq_homMk (s := X ⊗ 𝟙_ _) (t := X) (congrArg mk (List.append_nil X.word))⟩

/-- Two morphisms side by side are one drawn after the other, strands beside them. -/
theorem tensorHom_homMk {s t s' t' : PlanarWebCategory S rel} (f : s ⟶ t) (g : s' ⟶ t') :
    f ⊗ₘ g = f ▷ s' ≫ t ◁ g ∧ f ⊗ₘ g = s ◁ g ≫ f ▷ t' :=
  ⟨rfl, whisker_exchange' f g⟩

/-- The value of a web under a weight of its pieces. -/
def value (w : S.Piece → K) : S.Diagram K →ₐ[K] K :=
  FreeAlgebra.lift K fun x => w x.2.1

/-- The value of a list of layers. -/
theorem value_layerProd (w : S.Piece → K) (d : List S.Layer) :
    value w (layerProd K d) = (d.map fun x => w x.2.1).prod := by
  rw [layerProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun x _ => by simp [value])

/-- A weight is planar when it respects zigzags and turns. -/
def IsPlanar (w : S.Piece → K) : Prop :=
  (∀ c, w (.cup c) * w (.cap (S.dual c)) = 1) ∧
    ∀ v c, (S.legs v).head? = some c →
      w (.cup (S.dual c)) * w (.vertex v) * w (.cap (S.dual c)) = w (.vertex (S.turn v))

/-- A planar weight is an invariant of the morphisms of free webs. -/
theorem value_eq_of_homMk_eq {w : S.Piece → K} (hw : IsPlanar w)
    {s t : PlanarWebCategory S (fun _ _ => ∅ : S.Relations K)} {m m' : S.Diagram K}
    {hm : m ∈ webSpan K s.word t.word} {hm' : m' ∈ webSpan K s.word t.word}
    (h : homMk (s := s) (t := t) m hm = homMk m' hm') : value w m = value w m' := by
  have hwhisk : ∀ u v x, value w (whisk K u v x) = value w x := fun u v x => by
    have : (value w).comp (whisk K u v) = value w :=
      FreeAlgebra.hom_ext (funext fun l => by simp [value])
    exact DFunLike.congr_fun this x
  have key : ∀ x ∈ ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod
      (allRelations (fun _ _ => ∅ : S.Relations K)) () s.word t.word, value w x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, v, x', y', ρ, α, β, hρ, -, -, -, rfl⟩ := hx
      suffices value w ρ = 0 by rw [map_mul, map_mul, hwhisk, this, mul_zero, zero_mul]
      rcases hρ with hR | ⟨p, g, q, g', r, -, -, rfl⟩
      · rcases hR with ⟨a, b, hab, rfl⟩ | hR
        · rw [map_sub, value_layerProd, value_layerProd, sub_eq_zero]
          cases hab with
          | exchange a p b p' c => simp [mul_comm]
          | zigzagLeft c => simp [hw.1]
          | zigzagRight c =>
            have e := hw.1 (S.dual c)
            rw [S.dual_dual] at e
            simpa using e
          | turn v c t hv => simpa [mul_assoc] using hw.2 v c (by simp [hv])
        · exact absurd hR (Set.notMem_empty _)
      · simp [value, mul_comm]
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]
  exact sub_eq_zero.1 (by rw [← map_sub]; exact key _ (Hom₂.mk_eq_mk_iff.1 h))

/-- A weight of oriented pieces: `2` on the cup that starts upwards, and a number on vertices. -/
def weight (x : ℚ) : oriented.Piece → ℚ
  | .cup true => 2
  | .cup false => 1
  | .cap true => 1
  | .cap false => 1 / 2
  | .vertex _ => x

/-- With vertices of weight `0` the weight is planar. -/
theorem isPlanar_weight : IsPlanar (weight 0) := by
  refine ⟨fun c => ?_, fun v c _ => ?_⟩
  · cases c <;> simp [weight, oriented]
  · simp [weight]

/-- The loop is not the empty web in the free category. -/
theorem loop_ne_id :
    PlanarWebCategory.cup (S := oriented) (fun _ _ => ∅ : oriented.Relations ℚ) true ≫
      PlanarWebCategory.cap (fun _ _ => ∅ : oriented.Relations ℚ) true ≠ 𝟙 _ := fun h => by
  have e := value_eq_of_homMk_eq isPlanar_weight h
  simp [value, layer, weight] at e

/-- Loops of the two orientations differ in the free category. -/
theorem loop_ne_loop :
    (homMk (layer ℚ [] (.cup true) [] * layer ℚ [] (.cap true) [])
        (mul_mem_cells (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩) (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩)) :
      (⟨[]⟩ : PlanarWebCategory oriented (fun _ _ => ∅ : oriented.Relations ℚ)) ⟶ ⟨[]⟩) ≠
    homMk (layer ℚ [] (.cup false) [] * layer ℚ [] (.cap false) [])
        (mul_mem_cells (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩) (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩)) :=
  fun h => by
    have e := value_eq_of_homMk_eq isPlanar_weight h
    norm_num [value, layer, weight] at e

/-- The loop as a web. -/
def loopWeb : oriented.Web [] [] :=
  ⟨[([], .cup true, []), ([], .cap true, [])], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The cup as a web. -/
def cupWeb : oriented.Web [] [true, false] :=
  ⟨[([], .cup true, [])], rfl, rfl, rfl, rfl⟩

/-- A vertex as a web. -/
def vertexWeb : oriented.Web [] [true, true, true] :=
  ⟨[([], .vertex true, [])], rfl, rfl, rfl, rfl⟩

/-- Isotopic webs have the same value. -/
theorem value_eq_of_isotopic {s t : List oriented.Colour} {d d' : oriented.Web s t}
    (h : Isotopic d d') :
    value (weight 0) (layerProd ℚ d.1) = value (weight 0) (layerProd ℚ d'.1) := by
  induction h with
  | rel a b h =>
    exact value_eq_of_homMk_eq (s := ⟨s⟩) (t := ⟨t⟩) isPlanar_weight (homMk_eq_of_isotopyStep h)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The loop contains a cup. -/
theorem contains_cupWeb : Contains loopWeb cupWeb :=
  ⟨[], [], [], [([], .cap true, [])], loopWeb, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl,
    Relation.EqvGen.refl _⟩

/-- The loop contains no vertex, whatever isotopy is applied to it. -/
theorem not_contains_vertexWeb : ¬ Contains loopWeb vertexWeb := by
  rintro ⟨l, r, below, above, d', -, -, he, hi⟩
  have e := value_eq_of_isotopic hi
  rw [he, value_layerProd, value_layerProd] at e
  norm_num [loopWeb, vertexWeb, whiskLayers, weight] at e

/-- The loop is not isotopic to the empty web. -/
theorem not_isotopic_empty : ¬ Isotopic loopWeb ⟨[], rfl⟩ := fun h => by
  have e := value_eq_of_isotopic h
  rw [value_layerProd, value_layerProd] at e
  norm_num [loopWeb, weight] at e

/-- The two sides of an elementary move fit together between its two boundary words. -/
theorem isotopyMove_isWeb {S : PlanarWebSignature} {s t : List S.Colour} {x y : List S.Layer}
    (h : S.IsotopyMove s t x y) : S.IsWeb s t x ∧ S.IsWeb s t y := by
  cases h <;> simp_all [IsWeb, isDiag_cons_iff, isDiag_nil_iff, Piece.dom, Piece.cod, S.legs_turn,
    S.dual_dual, List.rotate_cons_succ, List.append_assoc]

/-- An oriented strand bent to the left and a turned source are elementary moves. -/
theorem isotopyMove_oriented :
    oriented.IsotopyMove [true] [true]
        [([], .cup true, [true]), ([true], .cap false, [])] [] ∧
      oriented.IsotopyMove [] [true, true, true]
        [([], .cup false, []), ([false], .vertex true, [true]),
          ([], .cap false, [true, true, true])]
        [([], .vertex true, [])] :=
  ⟨.zigzagLeft (S := oriented) true, .turn (S := oriented) true true [true, true] rfl⟩

/-- An elementary move keeps the number of vertices, and it does not remove a closed loop. -/
theorem isotopyMove_vertices {S : PlanarWebSignature} {s t : List S.Colour} {x y : List S.Layer}
    (h : S.IsotopyMove s t x y) :
    (x.map fun l => match l.2.1 with | .vertex _ => 1 | _ => 0).sum =
        ((y.map fun l => match l.2.1 with | .vertex _ => 1 | _ => 0).sum : ℕ) ∧
      (s = [] → y = [] → t ≠ []) := by
  cases h <;> simp [add_comm]

/-- No elementary move removes a closed loop. -/
theorem not_isotopyMove_loop :
    ¬ oriented.IsotopyMove [] [] [([], .cup true, []), ([], .cap true, [])] [] := fun h =>
  (isotopyMove_vertices h).2 rfl rfl rfl

/-- In the classes of webs a strand bent at a cup is straight, while a loop is not the empty
web. -/
theorem webClass_values :
    (Quot.mk _ (⟨[([], .cup true, [true]), ([true], .cap (oriented.dual true), [])],
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ : oriented.Web [true] [true]) :
        oriented.WebClass [true] [true]) = Quot.mk _ ⟨[], rfl⟩ ∧
      (Quot.mk _ loopWeb : oriented.WebClass [] []) ≠ Quot.mk _ ⟨[], rfl⟩ :=
  ⟨Quot.sound ⟨[], [], [true], [true],
      [([], .cup true, [true]), ([true], .cap (oriented.dual true), [])], [], [], [],
      IsotopyMove.zigzagLeft (S := oriented) true, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      rfl, by simp [whiskLayers], by simp [whiskLayers]⟩,
    fun h => not_isotopic_empty (Quot.eqvGen_exact h)⟩

/-- The classes of a web and of the webs that differ from it are not all one class. -/
theorem exists_webClass_ne : ∃ c c' : oriented.WebClass [] [], c ≠ c' :=
  ⟨_, _, webClass_values.2⟩

/-- Twice the empty web is not the empty web. -/
theorem two_smul_id_ne :
    (2 : ℚ) • 𝟙 (⟨[]⟩ : PlanarWebCategory oriented (fun _ _ => ∅ : oriented.Relations ℚ)) ≠
      𝟙 _ := fun h => by
  have e := value_eq_of_homMk_eq isPlanar_weight
    ((Hom₂.mk_smul (2 : ℚ) (one_mem_cells () [])).trans h)
  norm_num [value] at e

/-- Unoriented strands of two kinds, without vertices. -/
abbrev twoKinds : PlanarWebSignature where
  Colour := Fin 2
  Vertex := Empty
  dual c := c
  dual_dual _ := rfl
  legs := Empty.elim
  turn v := v
  legs_turn v := v.elim
  turn_orbit v := v.elim

/-- Two cups side by side, the left one lower. -/
def cupsLeftFirst : twoKinds.Web [] [(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] :=
  ⟨[([], .cup (0 : Fin 2), []), ([(0 : Fin 2), (0 : Fin 2)], .cup (1 : Fin 2), [])],
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two cups side by side, the right one lower. -/
def cupsRightFirst : twoKinds.Web [] [(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)] :=
  ⟨[([], .cup (1 : Fin 2), []), ([], .cup (0 : Fin 2), [(1 : Fin 2), (1 : Fin 2)])],
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two distant cups may be drawn at either height. -/
theorem webClass_exchange :
    @Eq (twoKinds.WebClass [] [(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)])
      (Quot.mk _ cupsLeftFirst) (Quot.mk _ cupsRightFirst) :=
  Quot.sound ⟨[], [], [], [(0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (1 : Fin 2)], _, _, [], [],
    .exchange (S := twoKinds) [] (.cup (0 : Fin 2)) [] (.cup (1 : Fin 2)) [],
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- A strand bent at a cup between two strands of the other kind. -/
def zigzagBetween : twoKinds.Web [(1 : Fin 2), (0 : Fin 2), (1 : Fin 2)]
    [(1 : Fin 2), (0 : Fin 2), (1 : Fin 2)] :=
  ⟨[([(1 : Fin 2)], .cup (0 : Fin 2), [(0 : Fin 2), (1 : Fin 2)]),
      ([(1 : Fin 2), (0 : Fin 2)], .cap (0 : Fin 2), [(1 : Fin 2)])],
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A zigzag drawn between two strands is straight. -/
theorem webClass_zigzag_between :
    @Eq (twoKinds.WebClass [(1 : Fin 2), (0 : Fin 2), (1 : Fin 2)]
        [(1 : Fin 2), (0 : Fin 2), (1 : Fin 2)])
      (Quot.mk _ zigzagBetween) (Quot.mk _ ⟨[], rfl⟩) :=
  Quot.sound ⟨[(1 : Fin 2)], [(1 : Fin 2)], [(0 : Fin 2)], [(0 : Fin 2)], _, [], [], [],
    .zigzagLeft (S := twoKinds) (0 : Fin 2), ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
    rfl, rfl, rfl⟩

/-- A loop of kind `0` to the left of a strand of kind `1`. -/
def loopLeft : twoKinds.Web [(1 : Fin 2)] [(1 : Fin 2)] :=
  ⟨[([], .cup (0 : Fin 2), [(1 : Fin 2)]), ([], .cap (0 : Fin 2), [(1 : Fin 2)])],
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The same loop to the right of the strand. -/
def loopRight : twoKinds.Web [(1 : Fin 2)] [(1 : Fin 2)] :=
  ⟨[([(1 : Fin 2)], .cup (0 : Fin 2), []), ([(1 : Fin 2)], .cap (0 : Fin 2), [])],
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-example: planar isotopy slides no loop across a strand; that is a relation which a spider
may or may not have. -/
theorem webClass_loop_sides_ne :
    ¬ @Eq (twoKinds.WebClass [(1 : Fin 2)] [(1 : Fin 2)]) (Quot.mk _ loopLeft)
      (Quot.mk _ loopRight) := fun h =>
  haveI : IsEmpty twoKinds.Vertex := inferInstanceAs (IsEmpty Empty)
  not_isotopic_loop_sides (S := twoKinds) (0 : Fin 2) (1 : Fin 2) loopLeft loopRight rfl rfl
    (Quot.eqvGen_exact h)

/-- A loop between two strands of different kinds. -/
def loopBetween : twoKinds.Web [(0 : Fin 2), (1 : Fin 2)] [(0 : Fin 2), (1 : Fin 2)] :=
  ⟨[([(0 : Fin 2)], .cup (0 : Fin 2), [(1 : Fin 2)]),
      ([(0 : Fin 2)], .cap (0 : Fin 2), [(1 : Fin 2)])],
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The loop of one kind. -/
def plainLoop : twoKinds.Web [] [] :=
  ⟨[([], .cup (0 : Fin 2), []), ([], .cap (0 : Fin 2), [])], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A web contains a loop that lies between two of its strands. -/
theorem contains_loop_between : Contains loopBetween plainLoop :=
  ⟨[(0 : Fin 2)], [(1 : Fin 2)], [], [], loopBetween, rfl, rfl, rfl, Relation.EqvGen.refl _⟩

/-- The cap as a web. -/
def capWeb : oriented.Web [true, false] [] :=
  ⟨[([], .cap true, [])], rfl, rfl, rfl, rfl⟩

/-- The loop contains its cap, above the bottom layer. -/
theorem contains_capWeb : Contains loopWeb capWeb :=
  ⟨[], [], [([], .cup true, [])], [], loopWeb, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl,
    Relation.EqvGen.refl _⟩

/-! ### Objects -/

/-- The objects are exactly the words of colours. -/
theorem word_bijective :
    Function.Bijective (PlanarWebCategory.word : PlanarWebCategory S rel → List S.Colour) :=
  ⟨fun X Y h => by cases X; cases Y; cases h; rfl, fun w => ⟨⟨w⟩, rfl⟩⟩

/-- Two orientations of a strand give two to the power `n` objects with `n` strands. -/
theorem card_objects (rel : oriented.Relations K) (n : ℕ) :
    Nat.card {X : PlanarWebCategory oriented rel // X.word.length = n} = 2 ^ n := by
  have e : {X : PlanarWebCategory oriented rel // X.word.length = n} ≃ List.Vector Bool n :=
    ⟨fun X => ⟨X.1.word, X.2⟩, fun w => ⟨⟨w.1⟩, w.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_vector, Fintype.card_bool]

/-- A word with its strands in the other order is another object. -/
theorem mk_swap_ne {a b : S.Colour} (h : a ≠ b) :
    (⟨[a, b]⟩ : PlanarWebCategory S rel) ≠ ⟨[b, a]⟩ :=
  fun e => h (List.cons.inj (congrArg PlanarWebCategory.word e)).1

/-! ### Pieces -/

/-- A generating piece has all its ends on one side. -/
theorem piece_one_sided (p : S.Piece) : p.dom = [] ∨ p.cod = [] := by
  cases p <;> simp [Piece.dom, Piece.cod]

/-- Every cup and every cap joins a strand to one of the dual colour, and a vertex shows its
legs. -/
theorem piece_ends (c : S.Colour) (v : S.Vertex) :
    (Piece.cup c : S.Piece).cod = [c, S.dual c] ∧ (Piece.cap c : S.Piece).dom = [c, S.dual c] ∧
      (Piece.vertex v : S.Piece).cod = S.legs v :=
  ⟨rfl, rfl, rfl⟩

/-- Two orientations, a source and a sink give two cups, two caps and two vertices. -/
theorem card_piece_oriented : Nat.card oriented.Piece = 6 := by
  have e : oriented.Piece ≃ Bool ⊕ Bool ⊕ Bool :=
    ⟨fun p => match p with
      | .cup c => .inl c
      | .cap c => .inr (.inl c)
      | .vertex v => .inr (.inr v),
     fun x => match x with
      | .inl c => .cup c
      | .inr (.inl c) => .cap c
      | .inr (.inr v) => .vertex v,
     fun p => by cases p <;> rfl,
     fun x => by rcases x with c | c | c <;> rfl⟩
  rw [Nat.card_congr e]
  simp

/-- A piece is one bare arc, above or below, or one vertex: nothing else may sit in a layer. -/
theorem piece_ends_shape (p : S.Piece) :
    (∃ c, p.dom = [] ∧ p.cod = [c, S.dual c]) ∨ (∃ c, p.dom = [c, S.dual c] ∧ p.cod = []) ∨
      ∃ v, p.dom = [] ∧ p.cod = S.legs v := by
  cases p with
  | cup c => exact .inl ⟨c, rfl, rfl⟩
  | cap c => exact .inr (.inl ⟨c, rfl, rfl⟩)
  | vertex v => exact .inr (.inr ⟨v, rfl, rfl⟩)

/-- Without vertices no strand ends inside a web: no web has a single end. -/
theorem no_free_end (c : twoKinds.Colour) (d : List twoKinds.Layer) :
    ¬ twoKinds.IsWeb [] [c] d := by
  have key : ∀ (d : List twoKinds.Layer) (s t : List twoKinds.Colour),
      twoKinds.IsWeb s t d → Even (s.length + t.length) := by
    intro d
    induction d with
    | nil => intro s t h; exact ⟨s.length, by rw [isDiag_nil_iff.1 h]⟩
    | cons x d ih =>
      intro s t h
      obtain ⟨a, p, b⟩ := x
      obtain ⟨-, -, hs, hd⟩ := h
      obtain ⟨k, hk⟩ := ih _ _ hd
      subst hs
      rcases p with e | e | v
      · refine ⟨k - 1, ?_⟩
        simp [Piece.dom, Piece.cod] at hk ⊢
        omega
      · refine ⟨k + 1, ?_⟩
        simp [Piece.dom, Piece.cod] at hk ⊢
        omega
      · exact v.elim
  exact fun h => by simpa using key d _ _ h

/-- Two strands of different kinds cannot change places in the plane. -/
theorem no_crossing (d : List twoKinds.Layer) :
    ¬ twoKinds.IsWeb [(0 : Fin 2), (1 : Fin 2)] [(1 : Fin 2), (0 : Fin 2)] d := by
  let g : twoKinds.Colour → Equiv.Perm (Fin 3) := ![Equiv.swap 0 1, Equiv.swap 1 2]
  have hg : ∀ c x, g c * (g c * x) = x := by decide
  have key : ∀ (d : List twoKinds.Layer) (s t : List twoKinds.Colour),
      twoKinds.IsWeb s t d → (s.map g).prod = (t.map g).prod := by
    intro d
    induction d with
    | nil => intro s t h; rw [isDiag_nil_iff.1 h]
    | cons x d ih =>
      intro s t h
      obtain ⟨a, p, b⟩ := x
      obtain ⟨-, -, hs, hd⟩ := h
      rw [← ih _ _ hd, hs]
      rcases p with e | e | v
      · simp [Piece.dom, Piece.cod, hg]
      · simp [Piece.dom, Piece.cod, hg]
      · exact v.elim
  exact fun h => absurd (key d _ _ h) (by decide)

/-- One leg of a vertex can be taken down by a cap, so the vertex with its legs up is enough. -/
theorem exists_web_leg_down (v : S.Vertex) (c : S.Colour) (t : List S.Colour)
    (h : S.legs v = c :: t) : ∃ d, S.IsWeb [S.dual c] t d :=
  ⟨[([S.dual c], .vertex v, []), ([], .cap (S.dual c), t)], rfl, rfl, rfl, rfl, rfl,
    by simp [Piece.dom, Piece.cod, h, S.dual_dual], by simp [Piece.cod, isDiag_nil_iff]⟩

/-- The strands and vertex of B2 webs: single and double strands and one vertex on two singles
and a double, read from each of its legs. -/
abbrev singleDouble : PlanarWebSignature where
  Colour := Bool
  Vertex := Fin 3
  dual c := c
  dual_dual _ := rfl
  legs i := [false, false, true].rotate i
  turn i := i + 1
  legs_turn i := by fin_cases i <;> rfl
  turn_orbit i := .inr ⟨List.cons_ne_nil _ _ ∘ List.rotate_eq_nil_iff.1, by
    rw [List.length_rotate]
    exact minimalPeriod_eq_of_iterate (by decide : (0 : ℕ) < 3) (by fin_cases i <;> rfl)
      (by decide +revert)⟩

/-- A double strand forks into two singles and they join again: a bigon of B2. -/
theorem singleDouble_bigon :
    singleDouble.IsWeb [true] [true]
      [([true], .vertex (2 : Fin 3), []), ([], .cap true, [false, false]),
        ([false, false], .vertex (0 : Fin 3), []), ([false], .cap false, [false, true]),
        ([], .cap false, [true])] := by
  repeat' constructor

/-- The labels of webs for `SL_n`: oriented strands `1, …, n - 1`, and a merge for every two labels
with a sum in range, read from each of its three legs. -/
def mergeLabels (n : ℕ) : PlanarWebSignature where
  Colour := {k : ℕ // 0 < k ∧ k < n} × Bool
  Vertex := {w : {k : ℕ // 0 < k ∧ k < n} × {k : ℕ // 0 < k ∧ k < n} // w.1.1 + w.2.1 < n} × Fin 3
  dual c := (c.1, !c.2)
  dual_dual c := by simp
  legs v := [(v.1.1.2, false), (v.1.1.1, false),
    (⟨v.1.1.1.1 + v.1.1.2.1, by have := v.1.1.1.2; omega, v.1.2⟩, true)].rotate v.2
  turn v := (v.1, v.2 + 1)
  legs_turn v := by
    obtain ⟨w, i⟩ := v
    fin_cases i <;> rfl
  turn_orbit v := .inr ⟨List.cons_ne_nil _ _ ∘ List.rotate_eq_nil_iff.1, by
    rw [List.length_rotate]
    obtain ⟨w, i⟩ := v
    refine minimalPeriod_eq_of_iterate (by norm_num) (by fin_cases i <;> rfl) fun j hj h => ?_
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j
    · rfl
    all_goals (fin_cases i <;> simp_all [Prod.ext_iff])⟩

/-- In `SL₄` two upward strands `1` and `2` merge into a strand `3`. -/
theorem mergeLabels_merge :
    ∃ d, (mergeLabels 4).IsWeb [(⟨1, by decide⟩, true), (⟨2, by decide⟩, true)]
      [(⟨3, by decide⟩, true)] d :=
  ⟨[([(⟨1, by decide⟩, true), (⟨2, by decide⟩, true)],
      .vertex (⟨(⟨1, by decide⟩, ⟨2, by decide⟩), by decide⟩, 0), []),
    ([(⟨1, by decide⟩, true)], .cap (⟨2, by decide⟩, true),
      [(⟨1, by decide⟩, false), (⟨3, by decide⟩, true)]),
    ([], .cap (⟨1, by decide⟩, true), [(⟨3, by decide⟩, true)])], by repeat' constructor⟩

/-! ### Labels with a marked first leg -/

/-- The local models given by labels: a set of labels for every word of colours, one leg of
every labelled vertex being marked.  A vertex is a label with the place of the leg where reading
starts, and turning moves that place on by one. -/
def marked (X : Type) (star : X → X) (hstar : ∀ x, star (star x) = x) (L : List X → Type) :
    PlanarWebSignature where
  Colour := X
  Vertex := (u : List X) × L u × Fin (max u.length 1)
  dual := star
  dual_dual := hstar
  legs v := v.1.rotate v.2.2
  turn v := ⟨v.1, v.2.1, ⟨(v.2.2 + 1) % max v.1.length 1,
    Nat.mod_lt _ (lt_of_lt_of_le Nat.one_pos (le_max_right _ _))⟩⟩
  legs_turn v := by
    obtain ⟨u, l, i⟩ := v
    change u.rotate ((i + 1) % max u.length 1) = (u.rotate i).rotate 1
    rw [List.rotate_rotate]
    rcases u with _ | ⟨a, u⟩
    · simp
    · generalize (i : ℕ) = j
      rw [show max (a :: u).length 1 = (a :: u).length from max_eq_left (Nat.succ_pos _),
        List.rotate_mod]
  turn_orbit v := by
    obtain ⟨u, l, i⟩ := v
    have key : ∀ j : ℕ, (fun w : (u : List X) × L u × Fin (max u.length 1) =>
        (⟨w.1, w.2.1, ⟨(w.2.2 + 1) % max w.1.length 1,
          Nat.mod_lt _ (lt_of_lt_of_le Nat.one_pos (le_max_right _ _))⟩⟩ :
            (u : List X) × L u × Fin (max u.length 1)))^[j] ⟨u, l, i⟩ =
        ⟨u, l, ⟨(i + j) % max u.length 1,
          Nat.mod_lt _ (lt_of_lt_of_le Nat.one_pos (le_max_right _ _))⟩⟩ := by
      intro j
      induction j with
      | zero => simp [Nat.mod_eq_of_lt i.2]
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih]
        simp [Nat.mod_add_mod, add_assoc]
    have hi := i.2
    rcases Nat.eq_zero_or_pos u.length with h | h
    · refine .inl (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext ?_))))
      simp only [h] at hi ⊢
      simp; omega
    · refine .inr ⟨fun e => ?_, ?_⟩
      · have e' : (u.rotate i).length = 0 := by rw [show u.rotate i = [] from e]; rfl
        simp at e'
        simp [e'] at h
      · rw [List.length_rotate]
        refine minimalPeriod_eq_of_iterate h ?_ fun j hj hij => ?_
        · rw [key]
          refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext ?_)))
          simp only [max_eq_left (Nat.one_le_iff_ne_zero.2 h.ne')] at hi ⊢
          simp [Nat.mod_eq_of_lt hi]
        · rw [key] at hij
          have e : ((i : ℕ) + j) % max u.length 1 = (i : ℕ) % max u.length 1 := by
            rw [Nat.mod_eq_of_lt hi]
            exact congrArg (fun y : Fin (max u.length 1) => (y : ℕ))
              (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj hij).2))
          have e' : Nat.ModEq (max u.length 1) j 0 := Nat.ModEq.add_left_cancel' (i : ℕ) e
          rw [max_eq_left (Nat.one_le_iff_ne_zero.2 h.ne')] at e'
          exact Nat.eq_zero_of_dvd_of_lt (Nat.modEq_zero_iff_dvd.1 e') hj

/-- The label of a vertex. -/
def labelOf {X : Type} {star : X → X} {hstar : ∀ x, star (star x) = x} {L : List X → Type} :
    (marked X star hstar L).Piece → Multiset ((u : List X) × L u)
  | .vertex v => {⟨v.1, v.2.1⟩}
  | _ => 0

/-- The labels of the vertices of a web, with their multiplicities. -/
def labels {X : Type} {star : X → X} {hstar : ∀ x, star (star x) = x} {L : List X → Type}
    (d : List (marked X star hstar L).Layer) : Multiset ((u : List X) × L u) :=
  (d.map fun x => labelOf x.2.1).sum

/-- Isotopy never changes a label. -/
theorem marked_labels_invariant {X : Type} {star : X → X} {hstar : ∀ x, star (star x) = x}
    {L : List X → Type} {s t : List (marked X star hstar L).Colour}
    {d d' : (marked X star hstar L).Web s t} (h : Isotopic d d') :
    labels d.1 = labels d'.1 := by
  induction h with
  | rel a b h =>
    obtain ⟨l, r, s', t', x, y, below, above, hm, -, -, -, -, e, e'⟩ := h
    have key : labels x = labels y := by
      cases hm with
      | exchange => simp [labels, add_comm]
      | zigzagLeft => simp [labels, labelOf]
      | zigzagRight => simp [labels, labelOf]
      | turn v => simp [labels, labelOf, marked]
    simp only [labels, e, e', whiskLayers, List.map_append, List.map_map, List.sum_append,
      Function.comp_def] at key ⊢
    rw [key]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Labels with a marked first leg give all local models: every vertex is the image of a label
with a marked leg, and the turn is the moving of the mark. -/
theorem exists_turnMap_from_marked (S : PlanarWebSignature) :
    ∃ f : (marked S.Colour S.dual S.dual_dual fun u => {v : S.Vertex // S.legs v = u}).Vertex →
        S.Vertex,
      Function.Surjective f ∧ ∀ w, f ((marked _ _ _ _).turn w) = S.turn (f w) ∧
        S.legs (f w) = (marked S.Colour S.dual S.dual_dual
          fun u => {v : S.Vertex // S.legs v = u}).legs w := by
  refine ⟨fun w => S.turn^[w.2.2] w.2.1.1, fun v => ⟨⟨S.legs v, ⟨v, rfl⟩, ⟨0, by omega⟩⟩, rfl⟩,
    ?_⟩
  rintro ⟨u, ⟨v, rfl⟩, i⟩
  have hl : ∀ j, S.legs (S.turn^[j] v) = (S.legs v).rotate j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', S.legs_turn, ih, List.rotate_rotate]
  have hp : Function.IsPeriodicPt S.turn (max (S.legs v).length 1) v := by
    rcases Nat.eq_zero_or_pos (S.legs v).length with h | h
    · simpa [h, Function.IsPeriodicPt, Function.IsFixedPt] using
        turn_of_no_legs v (List.length_eq_zero_iff.1 h)
    · rw [max_eq_left (by omega)]
      exact S.turn_iterate v
  refine ⟨?_, hl _⟩
  change S.turn^[(i + 1) % max (S.legs v).length 1] v = S.turn (S.turn^[i] v)
  rw [hp.iterate_mod_apply, Function.iterate_succ_apply']

/-- A signature in which every vertex has a distinguished edge is the one given by labels with
that edge marked: vertices correspond to pairs of a label and a marked leg, compatibly with legs
and turning.  A label is a vertex chosen in each orbit. -/
theorem marked_of_free (S : PlanarWebSignature)
    (hfree : ∀ v, Function.minimalPeriod S.turn v = (S.legs v).length)
    (hne : ∀ v, S.legs v ≠ [])
    (L : List S.Colour → Type) (first : ∀ u, L u → S.Vertex) (hlegs : ∀ u l, S.legs (first u l) = u)
    (hrep : ∀ v, ∃! w : (u : List S.Colour) × L u, ∃ i, S.turn^[i] (first w.1 w.2) = v) :
    Function.Bijective (fun w : (marked S.Colour S.dual S.dual_dual L).Vertex =>
        S.turn^[w.2.2] (first w.1 w.2.1)) ∧
      ∀ w : (marked S.Colour S.dual S.dual_dual L).Vertex,
        S.legs (S.turn^[w.2.2] (first w.1 w.2.1)) =
          (marked S.Colour S.dual S.dual_dual L).legs w := by
  have hl : ∀ j v, S.legs (S.turn^[j] v) = (S.legs v).rotate j := by
    intro j v
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', S.legs_turn, ih, List.rotate_rotate]
  refine ⟨⟨?_, fun v => ?_⟩, fun w => (hl _ _).trans (congrArg (List.rotate · _) (hlegs _ _))⟩
  · rintro ⟨u, l, i⟩ ⟨u', l', i'⟩ h
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj ((hrep (S.turn^[(i' : ℕ)] (first u' l'))).unique
      (y₁ := ⟨u, l⟩) (y₂ := ⟨u', l'⟩) ⟨i, h⟩ ⟨i', rfl⟩)
    obtain rfl := eq_of_heq h'
    have hu : 0 < u.length := List.length_pos_iff.2 (hlegs u l ▸ hne (first u l))
    have hm : Function.minimalPeriod S.turn (first u l) = max u.length 1 := by
      rw [hfree, hlegs, max_eq_left hu]
    have e := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (lt_of_lt_of_eq i.2 hm.symm)
      (lt_of_lt_of_eq i'.2 hm.symm)).1 h
    exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext e)))
  · obtain ⟨⟨u, l⟩, j, hj⟩ := (hrep v).exists
    refine ⟨⟨u, l, ⟨j % max u.length 1,
      Nat.mod_lt _ (lt_of_lt_of_le Nat.one_pos (le_max_right _ _))⟩⟩, ?_⟩
    have hm : Function.minimalPeriod S.turn (first u l) = max u.length 1 := by
      rw [hfree, hlegs, max_eq_left (List.length_pos_iff.2 (hlegs u l ▸ hne (first u l)))]
    exact (hm ▸ Function.iterate_mod_minimalPeriod_eq).trans hj

/-- A vertex of four legs is read from its edges in one way or in four, never in two. -/
theorem turn_sq_eq_iff (v : S.Vertex) (h : (S.legs v).length = 4) :
    S.turn (S.turn v) = v ↔ S.turn v = v := by
  refine ⟨fun h2 => (S.turn_orbit v).resolve_right ?_, fun h1 => by rw [h1, h1]⟩
  rintro ⟨-, hp⟩
  have := Function.IsPeriodicPt.minimalPeriod_le (n := 2) two_pos (show S.turn^[2] v = v from h2)
  omega

/-- A vertex that is read differently from each of its edges has as many turns as legs. -/
theorem turns_injOn (v : S.Vertex) (h : S.turn v ≠ v) :
    Set.InjOn (fun i => S.turn^[i] v) (Set.Iio (S.legs v).length) := by
  rw [← ((S.turn_orbit v).resolve_left h).2]
  exact Function.iterate_injOn_Iio_minimalPeriod

/-! ### Free webs and their isotopy classes -/

variable (K) in
/-- The free webs between two words are the formal combinations of the isotopy classes, a web
standing for its class. -/
theorem hom_free_equiv (S : PlanarWebSignature)
    (s t : PlanarWebCategory S (fun _ _ => ∅ : S.Relations K)) :
    ∃ e : (s ⟶ t) ≃ₗ[K] (S.WebClass s.word t.word →₀ K),
      ∀ d : S.Web s.word t.word,
        e (homMk (layerProd K d.1) (prod_mem_cells d.2)) =
          Finsupp.single (Quot.mk _ d : S.WebClass s.word t.word) 1 :=
  ⟨freeEquiv, fun d => freeEquiv_ofWebClass (Quot.mk _ d)⟩

/-- The classes of free webs are linearly independent and they span. -/
theorem ofWebClass_basis (S : PlanarWebSignature)
    (s t : PlanarWebCategory S (fun _ _ => ∅ : S.Relations K)) :
    LinearIndependent K (ofWebClass : S.WebClass s.word t.word → (s ⟶ t)) ∧
      Submodule.span K (Set.range (ofWebClass : S.WebClass s.word t.word → (s ⟶ t))) = ⊤ := by
  let b : Module.Basis (S.WebClass s.word t.word) K (s ⟶ t) := .ofRepr freeEquiv
  have hb : (b : S.WebClass s.word t.word → (s ⟶ t)) = ofWebClass := funext fun c =>
    freeEquiv.injective ((LinearEquiv.apply_symm_apply _ _).trans (freeEquiv_ofWebClass c).symm)
  exact hb ▸ ⟨b.linearIndependent, b.span_eq⟩

/-- `n` loops as a list of layers. -/
def loops : ℕ → List oriented.Layer
  | 0 => []
  | n + 1 => ([], .cup true, []) :: ([], .cap true, []) :: loops n

/-- Loops are webs without ends. -/
theorem loops_isWeb : ∀ n, oriented.IsWeb [] [] (loops n)
  | 0 => rfl
  | n + 1 => ⟨rfl, rfl, rfl, rfl, rfl, rfl, loops_isWeb n⟩

/-- Different numbers of loops are different classes of webs. -/
theorem webClass_loops_injective :
    Function.Injective fun n => (Quot.mk _ ⟨loops n, loops_isWeb n⟩ : oriented.WebClass [] []) := by
  intro m n h
  have e := value_eq_of_isotopic (Quot.eqvGen_exact h)
  have hv : ∀ k, value (weight 0) (layerProd ℚ (loops k)) = (2 : ℚ) ^ k := by
    intro k
    rw [value_layerProd]
    induction k with
    | zero => simp [loops]
    | succ k ih =>
      simp only [loops, List.map_cons, List.prod_cons]
      rw [ih, pow_succ]
      simp only [weight]
      ring
  rw [hv, hv] at e
  exact Nat.pow_right_injective le_rfl (by exact_mod_cast e)

/-- A source and a sink side by side, an element of `B(+++−−−)`. -/
def sourceSink : oriented.Web [] [true, true, true, false, false, false] :=
  ⟨[([], .vertex true, []), ([true, true, true], .vertex false, [])], rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

/-- Two vertices side by side are the two pieces one after the other, the left one lower. -/
theorem tensor_vertices (u v : S.Vertex) :
    PlanarWebCategory.vertex rel u ⊗ₘ PlanarWebCategory.vertex rel v =
      homMk (layer K [] (.vertex u) [] * layer K (S.legs u) (.vertex v) [])
        (mul_mem_cells (y := S.legs u)
          (ι_mem_cells ⟨rfl, rfl, rfl, by simp [Piece.cod, isDiag_nil_iff]⟩)
          (ι_mem_cells ⟨rfl, rfl, by simp [Piece.dom],
            by simp [Piece.cod, isDiag_nil_iff]⟩)) := by
  simp only [PlanarWebCategory.vertex, eqToHom_eq_homMk]
  exact Hom₂.mk_congr (by simp [layer])

/-- In free webs the source and sink side by side are a member of a basis, so not zero. -/
theorem sourceSink_ne_zero :
    (ofWebClass (Quot.mk _ sourceSink) :
        (⟨[]⟩ : PlanarWebCategory oriented (fun _ _ => ∅ : oriented.Relations ℚ)) ⟶
          ⟨[true, true, true, false, false, false]⟩) ≠ 0 :=
  (ofWebClass_basis oriented _ _).1.ne_zero _

/-- Two cups side by side are the two pieces one after the other, the left one first. -/
theorem tensor_cups (a b : S.Colour) :
    PlanarWebCategory.cup rel a ⊗ₘ PlanarWebCategory.cup rel b =
      homMk (layer K [] (.cup a) [] * layer K [a, S.dual a] (.cup b) [])
        (mul_mem_cells (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩) (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩)) :=
  Hom₂.mk_congr (by simp [layer, ofColour])

/-- The left factor of a tensor product of two strands is the left letter of the word. -/
theorem tensor_word_order (a b : S.Colour) :
    (ofColour rel a ⊗ ofColour rel b).word = [a, b] :=
  rfl

/-- Scalars distribute over stacking and juxtaposition. -/
theorem smul_comp_tensor {X Y Z : PlanarWebCategory S rel} (c : K) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (c • f) ≫ g = c • (f ≫ g) ∧ (c • f) ▷ Z = c • f ▷ Z :=
  ⟨Linear.smul_comp _ _ _ c f g, smul_whiskerRight' c f Z⟩

/-! ### The structures on the category of webs -/

/-- A cap below a cup is not the pair of straight strands: in the category of webs two webs that are
stacked do not cancel. -/
theorem category_turnback_ne_id :
    (category (S := oriented) (rel := (fun _ _ => ∅ : oriented.Relations ℚ))).comp
        (PlanarWebCategory.cap (S := oriented) (fun _ _ => ∅) true)
        (PlanarWebCategory.cup (S := oriented) (fun _ _ => ∅) true) ≠
      category.id _ := fun h => by
  have e := value_eq_of_homMk_eq isPlanar_weight h
  simp [value, layer, weight] at e

/-- The sum of two free webs is no web: the coefficients of a web add up to one. -/
theorem preadditive_add_ne_web [Nontrivial K]
    {s t : PlanarWebCategory S (fun _ _ => ∅ : S.Relations K)} (a b c : S.WebClass s.word t.word) :
    (preadditive.homGroup s t).add (ofWebClass a) (ofWebClass b) ≠ ofWebClass c := fun h => by
  have e := congrArg (fun f => (freeEquiv f).sum fun _ r => r) h
  change (freeEquiv (ofWebClass a + ofWebClass b)).sum (fun _ r => r) = _ at e
  simp [freeEquiv_ofWebClass, Finsupp.sum_add_index'] at e

/-- A multiple of a free web is a web only when the factor is one. -/
theorem linear_smul_eq_web_iff [Nontrivial K]
    {s t : PlanarWebCategory S (fun _ _ => ∅ : S.Relations K)} (r : K)
    (a b : S.WebClass s.word t.word) :
    (linear.homModule s t).smul r (ofWebClass a) = ofWebClass b ↔ r = 1 ∧ a = b := by
  change r • (ofWebClass a : s ⟶ t) = _ ↔ _
  rw [← freeEquiv.injective.eq_iff, map_smul, freeEquiv_ofWebClass, freeEquiv_ofWebClass,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_single_iff]
  simp [and_comm]

/-- The tensor product of two strands of different colours depends on their order. -/
theorem monoidalCategoryStruct_tensorObj_ne {a b : S.Colour} (h : a ≠ b) :
    (monoidalCategoryStruct (rel := rel)).tensorObj (ofColour rel a) (ofColour rel b) ≠
      (monoidalCategoryStruct (rel := rel)).tensorObj (ofColour rel b) (ofColour rel a) :=
  mk_swap_ne h

/-! ### Tags on the strands of two colours

The free webs of the vector representation of `SL₂`: an oriented strand and two kinds of tags,
with a distinguished side.  Turning a tag moves its side. -/

/-- Oriented strands with tags. -/
abbrev tagged : PlanarWebSignature where
  Colour := Bool
  Vertex := Bool × Fin 2
  dual c := !c
  dual_dual := Bool.not_not
  legs v := [v.1, v.1]
  turn v := (v.1, v.2 + 1)
  legs_turn v := by simp [List.rotate]
  turn_orbit v := .inr ⟨List.cons_ne_nil _ _, by
    obtain ⟨e, i⟩ := v
    refine minimalPeriod_eq_of_iterate Nat.two_pos (by fin_cases i <;> rfl) ?_
    intro j hj h
    cases j with
    | zero => rfl
    | succ j =>
      obtain rfl : j = 0 := by simp at hj; omega
      fin_cases i <;> simp_all⟩

/-- The alternating form on a two-dimensional space on the tags, the identity pairing on cups
and caps. -/
def tagValue : tagged.Piece → List Bool → List (ℤ × List Bool)
  | .cup _, _ => [(1, [false, false]), (1, [true, true])]
  | .cap _, [a, b] => if a = b then [(1, [])] else []
  | .cap _, _ => []
  | .vertex v, _ =>
      [((-1) ^ v.2.1, [false, true]), (-(-1) ^ v.2.1, [true, false])]

/-- The strand model of the tags. -/
noncomputable def tagModel : StrandModel ℤ Piece.dom (Piece.cod (S := tagged)) Bool where
  ok _ _ := True
  loc := StateSum.locOf tagValue
  loc_mem p t ht := by
    have key : ∀ q ∈ tagValue p t, q.2.length = p.cod.length := by
      intro q hq
      rcases p with c | c | v
      · simp only [tagValue, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl
      · match t, hq with
        | [a, b], hq =>
          simp only [tagValue] at hq
          split_ifs at hq with hab
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            subst hq
            rfl
          · simp at hq
        | [], hq => simp [tagValue] at hq
        | [_], hq => simp [tagValue] at hq
        | _ :: _ :: _ :: _, hq => simp [tagValue] at hq
      · simp only [tagValue, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> rfl
    rw [StateSum.locOf, StateSum.toFinsupp]
    refine list_sum_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact Finsupp.single_mem_supported ℤ _
      (List.forall₂_iff_get.2 ⟨(key q hq).symm, fun _ _ _ => trivial⟩)

/-- A tag on an upward strand, the side given by `i`. -/
def tagLayers (i : Fin 2) : List tagged.Layer :=
  [([true], .vertex (false, i), []), ([], .cap true, [false])]

/-- A tag is a web that turns the strand round. -/
theorem tagLayers_isWeb (i : Fin 2) : tagged.IsWeb [true] [false] (tagLayers i) := by
  repeat' constructor

/-- A loop of tagged strands. -/
def tagLoop : List tagged.Layer :=
  [([], .cup true, []), ([], .cap true, [])]

/-- A loop is two, and a tag changes its sign with its side. -/
def twoColours : tagged.Relations ℤ := fun s t =>
  {m | (s = [] ∧ t = [] ∧ m = layerProd ℤ tagLoop - (2 : ℤ) • 1) ∨
    (s = [true] ∧ t = [false] ∧ m = layerProd ℤ (tagLayers 0) + layerProd ℤ (tagLayers 1))}

/-- Isotopy and the relations of two colours hold for the alternating form. -/
theorem tagModel_vanishes {x y : List tagged.Colour} {ρ : tagged.Diagram ℤ}
    (hρ : ρ ∈ tagged.isotopyRelations ℤ x y ∪ twoColours x y)
    {s : List Bool} (hs : s ∈ tagModel.states x) :
    stateOp tagModel.loc ρ (Finsupp.single s 1) = 0 := by
  have hs' := (List.Forall₂.length_eq hs).symm
  rcases hρ with ⟨u, w, hm, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · cases hm with
    | exchange a p b p' c =>
      refine tagModel.stateOp_exch (act := fun _ _ => ()) (reg := fun _ => ()) (a := ())
        (y := a ++ p.cod ++ b ++ p'.cod ++ c)
        ⟨a, p, b, p', c, ⟨rfl, rfl, by simp [List.append_assoc], rfl, rfl,
          by simp [List.append_assoc], by simp [isDiag_nil_iff]⟩, ⟨rfl, rfl,
          by simp [List.append_assoc], rfl, rfl, by simp [List.append_assoc],
          by simp [isDiag_nil_iff]⟩, ?_⟩ hs
      simp [layerProd]
    | zigzagLeft c =>
      refine StateSum.stateOp_eq_zero_of_evalTerms tagValue
        [(1, [([], .cup c, [c]), ([c], .cap (!c), [])]), (-1, [])] s
        (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
      obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
      cases c <;> cases i <;> decide
    | zigzagRight c =>
      refine StateSum.stateOp_eq_zero_of_evalTerms tagValue
        [(1, [([c], .cup (!c), []), ([], .cap c, [c])]), (-1, [])] s
        (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
      obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
      cases c <;> cases i <;> decide
    | turn v c t h =>
      obtain rfl := List.length_eq_zero_iff.1 hs'
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      obtain ⟨e, i⟩ := v
      refine StateSum.stateOp_eq_zero_of_evalTerms tagValue
        [(1, [([], .cup (!e), []), ([!e], .vertex (e, i), [e]), ([], .cap (!e), [e, e])]),
          (-1, [([], .vertex (e, i + 1), [])])] []
        (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
      cases e <;> fin_cases i <;> decide
  · refine StateSum.stateOp_eq_zero_of_evalTerms tagValue [(1, tagLoop), (-2, [])] s
      (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
    obtain rfl := List.length_eq_zero_iff.1 hs'
    decide
  · refine StateSum.stateOp_eq_zero_of_evalTerms tagValue
      [(1, tagLayers 0), (1, tagLayers 1)] s (by simp [layerProd, Algebra.smul_def]) ?_
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
    cases i <;> decide

/-- Webs of two colours with different operators are different morphisms, free or modulo the
relations. -/
theorem tagged_ne {rel : tagged.Relations ℤ} (hrel : ∀ x y, rel x y ⊆ twoColours x y)
    {s t : PlanarWebCategory tagged rel} {m n : tagged.Diagram ℤ}
    {hm : m ∈ webSpan ℤ s.word t.word} {hn : n ∈ webSpan ℤ s.word t.word}
    (σ o : List Bool) (hσ : σ.length = s.word.length)
    (hne : stateOp tagModel.loc m (Finsupp.single σ 1) o ≠
      stateOp tagModel.loc n (Finsupp.single σ 1) o) :
    (homMk m hm : s ⟶ t) ≠ homMk n hn := fun h => hne <| by
  rw [stateOp_eq_of_homMk_eq tagModel
    (fun x y ρ hρ _ τ hτ => tagModel_vanishes
      (hρ.imp id fun h' => hrel x y h') hτ) h
    (List.forall₂_iff_get.2 ⟨hσ.symm, fun _ _ _ => trivial⟩)]

/-- In free webs the side of a tag matters, and the two tags are not zero. -/
theorem free_tag_sides_ne :
    (homMk (layerProd ℤ (tagLayers 0)) (prod_mem_cells (tagLayers_isWeb 0)) :
        (⟨[true]⟩ : PlanarWebCategory tagged (fun _ _ => ∅ : tagged.Relations ℤ)) ⟶ ⟨[false]⟩) ≠
      homMk (layerProd ℤ (tagLayers 1)) (prod_mem_cells (tagLayers_isWeb 1)) := by
  refine tagged_ne (fun _ _ => Set.empty_subset _) [false] [true] rfl ?_
  simp only [show tagModel.loc = StateSum.locOf tagValue from rfl, layerProd,
    StateSum.stateOp_prod, StateSum.toFinsupp_apply]
  decide

/-- A tag and the tag with the other side are no isotopic webs. -/
theorem webClass_tag_sides_ne :
    (Quot.mk _ ⟨tagLayers 0, tagLayers_isWeb 0⟩ : tagged.WebClass [true] [false]) ≠
      Quot.mk _ ⟨tagLayers 1, tagLayers_isWeb 1⟩ := fun h =>
  free_tag_sides_ne (congrArg
    (ofWebClass (rel := (fun _ _ => ∅ : tagged.Relations ℤ)) (s := ⟨[true]⟩) (t := ⟨[false]⟩)) h)

/-- Two arcs on four ends, the first joining the first two ends and the other the last two. -/
def arcsBeside : tagged.Web [] [true, false, true, false] :=
  ⟨[([], .cup true, []), ([true, false], .cup true, [])], by repeat' constructor⟩

/-- Two arcs on four ends, one inside the other. -/
def arcsNested : tagged.Web [] [true, false, true, false] :=
  ⟨[([], .cup true, []), ([true], .cup false, [false])], by repeat' constructor⟩

/-- The two planar matchings of four ends are different webs. -/
theorem webClass_matchings_ne :
    (Quot.mk _ arcsBeside : tagged.WebClass [] [true, false, true, false]) ≠
      Quot.mk _ arcsNested := by
  intro h
  have hne : (homMk (layerProd ℤ arcsBeside.1) (prod_mem_cells arcsBeside.2) :
      (⟨[]⟩ : PlanarWebCategory tagged (fun _ _ => ∅ : tagged.Relations ℤ)) ⟶
        ⟨[true, false, true, false]⟩) ≠
      homMk (layerProd ℤ arcsNested.1) (prod_mem_cells arcsNested.2) := by
    refine tagged_ne (fun _ _ => Set.empty_subset _) [] [false, false, true, true] rfl ?_
    simp only [show tagModel.loc = StateSum.locOf tagValue from rfl, layerProd,
      StateSum.stateOp_prod, StateSum.toFinsupp_apply]
    decide
  exact hne (congrArg (ofWebClass (rel := (fun _ _ => ∅ : tagged.Relations ℤ)) (s := ⟨[]⟩)
    (t := ⟨[true, false, true, false]⟩)) h)

/-- A labelled vertex read from its distinguished leg shows the word of its label. -/
theorem marked_first_leg {X : Type} (star : X → X) (hstar : ∀ x, star (star x) = x)
    (L : List X → Type) (u : List X) (l : L u) :
    (marked X star hstar L).legs ⟨u, l, ⟨0, by omega⟩⟩ = u :=
  List.rotate_zero u

/-- In the quotient by the relations a tag changes its sign with its side and neither it nor
the empty web becomes zero. -/
theorem quotient_tag :
    (homMk (layerProd ℤ (tagLayers 0)) (prod_mem_cells (tagLayers_isWeb 0)) :
        (⟨[true]⟩ : PlanarWebCategory tagged twoColours) ⟶ ⟨[false]⟩) =
      -homMk (layerProd ℤ (tagLayers 1)) (prod_mem_cells (tagLayers_isWeb 1)) ∧
      (homMk (layerProd ℤ (tagLayers 0)) (prod_mem_cells (tagLayers_isWeb 0)) :
        (⟨[true]⟩ : PlanarWebCategory tagged twoColours) ⟶ ⟨[false]⟩) ≠ homMk 0 (zero_mem _) ∧
      (homMk 1 (one_mem_cells () []) :
        (⟨[]⟩ : PlanarWebCategory tagged twoColours) ⟶ ⟨[]⟩) ≠ homMk 0 (zero_mem _) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_neg_iff_add_eq_zero]
    exact (Hom₂.mk_add (prod_mem_cells (tagLayers_isWeb 0))
      (prod_mem_cells (tagLayers_isWeb 1))).symm.trans
        (homMk_eq_zero_of_mem (add_mem (prod_mem_cells (tagLayers_isWeb 0))
          (prod_mem_cells (tagLayers_isWeb 1))) (Or.inr ⟨rfl, rfl, rfl⟩))
  · refine tagged_ne (fun _ _ => subset_rfl) [false] [true] rfl ?_
    simp only [show tagModel.loc = StateSum.locOf tagValue from rfl, layerProd,
      StateSum.stateOp_prod, StateSum.toFinsupp_apply, map_zero, LinearMap.zero_apply,
      Finsupp.coe_zero, Pi.zero_apply]
    decide
  · refine tagged_ne (fun _ _ => subset_rfl) [] [] rfl ?_
    simp [stateOp_one]

/-- The relations act inside webs: a loop between any strands is twice those strands. -/
theorem quotient_loop_inside (a b : List Bool) :
    (homMk (whisk ℤ a b (layerProd ℤ tagLoop))
        (whisk_mem_cells a b (prod_mem_cells (x := []) (y := []) (by repeat' constructor))) :
      (⟨a ++ [] ++ b⟩ : PlanarWebCategory tagged twoColours) ⟶ ⟨a ++ [] ++ b⟩) = (2 : ℤ) • 𝟙 _ := by
  have h : DiagEq twoColours ([] : List Bool) [] (layerProd ℤ tagLoop) ((2 : ℤ) • 1) :=
    diagEq_of_rel (Or.inl ⟨rfl, rfl, rfl⟩) (prod_mem_cells (by repeat' constructor))
      (Submodule.smul_mem _ _ (one_mem_cells () _))
  refine (h.whisk a b).mk_eq.trans ?_
  exact (Hom₂.mk_congr (by rw [map_smul, map_one]; rfl)).trans
    (Hom₂.mk_smul (2 : ℤ) (one_mem_cells () _))

/-- The relations act below other webs: a loop under a tag is twice the tag. -/
theorem quotient_loop_below (i : Fin 2) :
    (homMk (layerProd ℤ ([([], .cup true, [true]), ([], .cap true, [true])] ++ tagLayers i))
        (prod_mem_cells (by repeat' constructor)) :
      (⟨[true]⟩ : PlanarWebCategory tagged twoColours) ⟶ ⟨[false]⟩) =
      (2 : ℤ) • homMk (layerProd ℤ (tagLayers i)) (prod_mem_cells (tagLayers_isWeb i)) := by
  have h : DiagEq twoColours ([] : List Bool) [] (layerProd ℤ tagLoop) ((2 : ℤ) • 1) :=
    diagEq_of_rel (Or.inl ⟨rfl, rfl, rfl⟩) (prod_mem_cells (by repeat' constructor))
      (Submodule.smul_mem _ _ (one_mem_cells () _))
  have h' := (h.whisk [] [true]).mul (DiagEq.refl (prod_mem_cells (tagLayers_isWeb i)))
  exact (Hom₂.mk_congr (by simp [layerProd, tagLoop, mul_assoc, whisk_ι])).trans
    (h'.mk_eq.trans ((Hom₂.mk_congr (by rw [map_smul, map_one, smul_mul_assoc, one_mul]; rfl)).trans
      (Hom₂.mk_smul (2 : ℤ) (prod_mem_cells (tagLayers_isWeb i)))))

/-! ### The pieces of `SL_n` webs -/

open Skein.CKM in
/-- The pieces give back the four vertices of `SL_n` webs: the fuse, the fork and the two tags
are each one vertex piece with the strands at the bottom bent down. -/
theorem sl_pieces_fuse_fork_tags (n : ℕ) :
    (∀ (k l : Label n) (h : k.1 + l.1 < n),
      (∃ d, (signature n).IsWeb [upward k, upward l] [upward (k.add l h)] d ∧ vertexCount d = 1) ∧
        ∃ d, (signature n).IsWeb [upward (k.add l h)] [upward k, upward l] d ∧
          vertexCount d = 1) ∧
      ∀ k : Label n,
        (∃ d, (signature n).IsWeb [upward k] [downward k.compl] d ∧ vertexCount d = 1) ∧
          ∃ d, (signature n).IsWeb [downward k] [upward k.compl] d ∧ vertexCount d = 1 := by
  refine ⟨fun k l h => ⟨⟨[([upward k, upward l], .vertex ⟨.merge k l h, (0 : Fin 3)⟩, []),
      ([upward k], .cap (upward l), [downward k, upward (k.add l h)]),
      ([], .cap (upward k), [upward (k.add l h)])], by repeat' constructor, rfl⟩,
    ⟨[([upward (k.add l h)], .vertex ⟨.split k l h, (0 : Fin 3)⟩, []),
      ([], .cap (upward (k.add l h)), [upward k, upward l])], by repeat' constructor, rfl⟩⟩,
    fun k => ⟨⟨[([upward k], .vertex ⟨.tagIn k, (0 : Fin 2)⟩, []),
      ([], .cap (upward k), [downward k.compl])], by repeat' constructor, rfl⟩,
    ⟨[([downward k], .vertex ⟨.tagOut k, (0 : Fin 2)⟩, []),
      ([], .cap (downward k), [upward k.compl])], by repeat' constructor, rfl⟩⟩⟩

open Skein.CKM in
/-- A fork is no bent fuse: it has two legs pointing away from it and a fuse has one. -/
theorem sl_fork_ne_fuse {n : ℕ} (k l k' l' : Label n) (h : k.1 + l.1 < n) (h' : k'.1 + l'.1 < n)
    (i j : Fin 3) :
    (signature n).legs ⟨.merge k l h, i⟩ ≠ (signature n).legs ⟨.split k' l' h', j⟩ := by
  intro e
  have e' := congrArg (fun w => (w.map Prod.snd).count (1 : ℤˣ)) e
  simp only [signature, VertexKind.baseLegs] at e'
  fin_cases i <;> fin_cases j <;> simp [List.rotate] at e'

open Skein.CKM in
/-- There are no other vertex pieces: the legs of a vertex of `SL_n` webs are those of a fuse, a
fork or a tag, read from some leg. -/
theorem sl_pieces_only {n : ℕ} (v : (signature n).Vertex) :
    ∃ i : ℕ,
      (∃ (k l : Label n) (h : k.1 + l.1 < n),
          (signature n).legs v = [downward l, downward k, upward (k.add l h)].rotate i ∨
            (signature n).legs v = [downward (k.add l h), upward k, upward l].rotate i) ∨
        ∃ k : Label n, (signature n).legs v = [downward k, downward k.compl].rotate i ∨
          (signature n).legs v = [upward k, upward k.compl].rotate i := by
  obtain ⟨x, j⟩ := v
  refine ⟨j, ?_⟩
  cases x with
  | merge k l h => exact .inl ⟨k, l, h, .inl rfl⟩
  | split k l h => exact .inl ⟨k, l, h, .inr rfl⟩
  | tagIn k => exact .inr ⟨k, .inl rfl⟩
  | tagOut k => exact .inr ⟨k, .inr rfl⟩

end Skein.PlanarWebCategory.Sanity
