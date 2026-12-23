/-
Checks of the G2 spider.
-/
import Canon.Skein.Spider.G2Spider
import Canon.Lemmas.Skein.Spider.G2.ThreeModel
import Canon.Lemmas.WebCategory.StateSum
import Canon.Lemmas.FurtherTheory.G2Spider.FlatPentagon
import Canon.Lemmas.FurtherTheory.G2Spider.Subcategory
import Canon.Lemmas.FurtherNotions.G2Spider.BothSpanning
import Canon.Lemmas.FurtherNotions.G2Spider.FaceValues
import Canon.Lemmas.Skein.Spider.G2.Assembly
import Canon.Skein.Spider.G2Signature.Sanity

/-!
# The G2 spider: what it imposes

On single strands, at `q = 1` over `ℤ` the loop and the square are imposed, and what is imposed
vanishes: a loop is `7`, a bigon `-6` and a monogon `0`.  Over the field `ℤ/13` at a square root
`5` of `-1` neither straight strands nor the vertex vanish, so a loop has one value only, and the
two pairings of four ends are independent.  At a parameter that is no root of unity the empty web
and the vertex do not vanish either, and with `k = 0, …, 6` ends the spider has dimensions
`1, 0, 1, 1, 4, 10, 35`.

On both strand types the loop of a double strand has the source's value, which does not vanish at a
parameter that is no root of unity, and a double edge is its expansion, which arcs and vertices
kill.  A face with one side and a double leg is zero, one with two sides and two double legs is
`q + 2 + q⁻¹` times a double strand, and the non-elliptic webs of both strand types span.  The
spider on single strands is the full subcategory on them of the one on both: every web with single
ends only is a combination of webs of single strands, and two such combinations are equal there only
if they are equal here.  The loop of a double strand has the source's value here once its strand is
expanded.

The elliptic pentagon is a combination of webs with fewer vertices.  The flat one, with a double
leg, is not at a parameter that is no root of unity.
-/

namespace Skein.G2.SpiderSanity

open CategoryTheory PresentedBicategory PlanarWebSignature FurtherTheory.G2Spider

variable {K : Type} [CommRing K] (v : Kˣ)

/-- The object of the spider that consists of `k` single strands. -/
abbrev ends (k : ℕ) : Spider v :=
  ⟨strands k⟩

/-- The object of the spider on both strand types that is the word `w`. -/
abbrev bothEnds (w : List signature.Colour) : G2.Spider v :=
  ⟨w⟩

/-- Over `ℤ` at `q = 1` the spider imposes the value `7` of a loop. -/
theorem loop_imposed :
    layerProd ℤ loopLayers - (power (1 : ℤˣ) 10 + power (1 : ℤˣ) 8 + power (1 : ℤˣ) 2 + 1 +
        power (1 : ℤˣ) (-2) + power (1 : ℤˣ) (-8) + power (1 : ℤˣ) (-10)) • 1 ∈
      Spider.imposed (1 : ℤˣ) [] [] :=
  Relation.loop

/-- Over `ℤ` at `q = 1` the spider imposes the square, a relation between two different words. -/
theorem square_imposed :
    layerProd ℤ (polygonLayers 2) + (power (1 : ℤˣ) 2 + power (1 : ℤˣ) (-2)) •
          (layerProd ℤ treeLayers + rotated 4 (layerProd ℤ treeLayers)) -
        (power (1 : ℤˣ) 2 + 1 + power (1 : ℤˣ) (-2)) •
          (layerProd ℤ [between 0 (.cup ()) 0, between 2 (.cup ()) 0] +
            layerProd ℤ [between 0 (.cup ()) 0, between 1 (.cup ()) 1]) ∈
      Spider.imposed (1 : ℤˣ) [] [(), (), (), ()] :=
  Relation.square

/-- At every parameter the spider imposes the pentagon: five trees less five strands beside
vertices. -/
theorem pentagon_imposed :
    layerProd K (polygonLayers 3) - ∑ i ∈ Finset.range 5,
        (rotated 5)^[i] (layerProd K fiveTreeLayers - layerProd K strandVertexLayers) ∈
      Spider.imposed v [] (strands 5) :=
  Relation.pentagon

/-- At every parameter the spider imposes that a monogon is zero. -/
theorem monogon_imposed :
    layerProd K monogonLayers ∈ Spider.imposed v [] (strands 1) :=
  Relation.monogon

open ThreeModel in
/-- At the square root `5` of `-1` in `ℤ/13` the imposed value of a loop is `-1`. -/
theorem loop_imposed_neg_one :
    layerProd (ZMod 13) loopLayers - (-1 : ZMod 13) • 1 ∈ Spider.imposed rootNegOne [] [] := by
  have h := Relation.loop (v := rootNegOne)
  rwa [show power rootNegOne 10 + power rootNegOne 8 + power rootNegOne 2 + 1 +
    power rootNegOne (-2) + power rootNegOne (-8) + power rootNegOne (-10) =
      (-1 : ZMod 13) by decide] at h

/-- A relation on single strands vanishes in the spider. -/
theorem relation_vanishes {s t : Spider v} {m : singleSignature.Diagram K}
    {hm : m ∈ webSpan K s.word t.word} (h : m ∈ singleRelations v s.word t.word) :
    (PlanarWebCategory.homMk m hm : s ⟶ t) = 0 :=
  (Hom₂.mk_eq_mk_iff.2 (mem_ideal_of_mem
    (R := PlanarWebCategory.allRelations (singleRelations v)) (Or.inr (by rwa [sub_zero]))
    (sub_mem hm (zero_mem _)))).trans Hom₂.mk_zero

/-- The objects are the numbers of single strands. -/
theorem objects_nat : Function.Bijective fun k : ℕ => ends v k := by
  refine ⟨fun a b h => ?_, fun X => ⟨X.word.length, ?_⟩⟩
  · simpa [ends, strands] using congrArg (fun X : Spider v => X.word.length) h
  · rcases X with ⟨w⟩
    exact congrArg PlanarWebCategory.mk (List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩).symm

/-- A combination of webs that is imposed as `m - n` gives an equation in the spider. -/
theorem homMk_eq {s t : Spider v} {m n : singleSignature.Diagram K}
    {hm : m ∈ webSpan K s.word t.word} {hn : n ∈ webSpan K s.word t.word}
    (h : m - n ∈ singleRelations v s.word t.word) :
    (PlanarWebCategory.homMk m hm : s ⟶ t) = PlanarWebCategory.homMk n hn :=
  Hom₂.mk_eq_mk_iff.2 (mem_ideal_of_mem
    (R := PlanarWebCategory.allRelations (singleRelations v)) (Or.inr h) (sub_mem hm hn))

/-- At every parameter, so for the source's indeterminate `q`, a loop is the source's value. -/
theorem loop_value :
    (PlanarWebCategory.homMk (layerProd K loopLayers) (prod_mem_cells loopLayers_isWeb) :
        ends v 0 ⟶ ends v 0) =
      (power v 10 + power v 8 + power v 2 + 1 + power v (-2) + power v (-8) + power v (-10)) •
        𝟙 (ends v 0) :=
  (homMk_eq v (hn := Submodule.smul_mem _ _ (one_mem_cells () _)) Relation.loop).trans
    (Hom₂.mk_smul _ (one_mem_cells () _))

/-- At every parameter a bigon is the source's multiple of a strand. -/
theorem bigon_value :
    (PlanarWebCategory.homMk (layerProd K bigonLayers) (prod_mem_cells bigonLayers_isWeb) :
        ends v 1 ⟶ ends v 1) =
      -(power v 6 + power v 4 + power v 2 + power v (-2) + power v (-4) + power v (-6)) •
        𝟙 (ends v 1) := by
  refine (homMk_eq v (hn := Submodule.smul_mem _ _ (one_mem_cells () _)) ?_).trans
    (Hom₂.mk_smul _ (one_mem_cells () _))
  rw [neg_smul, sub_neg_eq_add]
  exact Relation.bigon

/-- At every parameter a triangle is the source's multiple of a vertex. -/
theorem triangle_value (hv : singleSignature.IsWeb [] (strands 3) [between 0 (.vertex ()) 0]) :
    (PlanarWebCategory.homMk (layerProd K (polygonLayers 1))
          (prod_mem_cells (polygonLayers_isWeb 0)) : ends v 0 ⟶ ends v 3) =
      (power v 4 + 1 + power v (-4)) •
        (PlanarWebCategory.homMk (layerProd K [between 0 (.vertex ()) 0]) (prod_mem_cells hv) :
          ends v 0 ⟶ ends v 3) :=
  (homMk_eq v (hn := Submodule.smul_mem _ _ (prod_mem_cells hv)) Relation.triangle).trans
    (Hom₂.mk_smul _ (prod_mem_cells hv))

/-- At `q = 1` a loop is `7`. -/
theorem loop_seven :
    (PlanarWebCategory.homMk (layerProd ℤ loopLayers) (prod_mem_cells loopLayers_isWeb) :
        ends (1 : ℤˣ) 0 ⟶ ends (1 : ℤˣ) 0) = (7 : ℤ) • 𝟙 (ends (1 : ℤˣ) 0) :=
  (loop_value (1 : ℤˣ)).trans (congrArg (· • _) (by simp [power]))

/-- At `q = 1` a bigon is `-6` times a strand. -/
theorem bigon_minus_six :
    (PlanarWebCategory.homMk (layerProd ℤ bigonLayers) (prod_mem_cells bigonLayers_isWeb) :
        ends (1 : ℤˣ) 1 ⟶ ends (1 : ℤˣ) 1) =
      (-6 : ℤ) • 𝟙 (ends (1 : ℤˣ) 1) :=
  (bigon_value (1 : ℤˣ)).trans (congrArg (· • _) (by simp [power]))

/-- A monogon vanishes at every parameter. -/
theorem monogon_zero :
    (PlanarWebCategory.homMk (layerProd K monogonLayers) (prod_mem_cells monogonLayers_isWeb) :
        ends v 0 ⟶ ends v 1) = 0 :=
  relation_vanishes v Relation.monogon

open ThreeModel in
/-- The spider does not collapse: over the field `ℤ/13` at `q = -1` straight strands are not
zero. -/
theorem id_ne_zero : 𝟙 (ends rootNegOne 0) ≠ 0 := by
  intro h
  have := PlanarWebCategory.stateOp_eq_of_homMk_eq threeModel
    (fun _ _ _ hρ _ _ hs => three_vanishes hρ hs) (m := 1) (n := 0)
    (hm := one_mem_cells () _) (hn := zero_mem _) (h.trans Hom₂.mk_zero.symm)
    (σ := ([] : List (Fin 3))) List.Forall₂.nil
  rw [stateOp_one, map_zero] at this
  have h₀ := DFunLike.congr_fun this []
  simp at h₀
  exact absurd h₀ (by decide)

open ThreeModel in
/-- The generating vertex is not zero in the spider. -/
theorem vertex_ne_zero (hv : singleSignature.IsWeb [] (strands 3) [between 0 (.vertex ()) 0]) :
    (PlanarWebCategory.homMk (layerProd (ZMod 13) [between 0 (.vertex ()) 0]) (prod_mem_cells hv) :
        ends rootNegOne 0 ⟶ ends rootNegOne 3) ≠ 0 := by
  intro h
  have := PlanarWebCategory.stateOp_eq_of_homMk_eq threeModel
    (fun _ _ _ hρ _ _ hs => three_vanishes hρ hs) (hn := zero_mem _)
    (h.trans Hom₂.mk_zero.symm) (σ := ([] : List (Fin 3))) List.Forall₂.nil
  have e : stateOp threeModel.loc (layerProd (ZMod 13) [between 0 (.vertex ()) 0])
      (Finsupp.single [] 1) [0, 1, 2] = 1 := by
    rw [show threeModel.loc = StateSum.locOf threeValue from rfl, layerProd,
      StateSum.stateOp_prod, StateSum.toFinsupp_apply]
    decide
  rw [this, map_zero] at e
  exact absurd e (by simp only [LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]; decide)

open ThreeModel in
/-- So what the spider imposes there kills neither the empty web nor the vertex: its relations are
consistent. -/
theorem imposed_ne_zero :
    𝟙 (⟨[]⟩ : PlanarWebCategory singleSignature (Spider.imposed rootNegOne)) ≠ 0 ∧
      PlanarWebCategory.vertex (Spider.imposed rootNegOne) () ≠ 0 :=
  ⟨id_ne_zero, fun h => vertex_ne_zero (by repeat' constructor)
    ((PlanarWebCategory.homMk_congr (by simp [layerProd, layer]; rfl)).trans h)⟩

open ThreeModel in
/-- So a loop has one value only: the source's, which is `-1` at `q = -1`. -/
theorem loop_unique (c : ZMod 13) :
    (PlanarWebCategory.homMk (layerProd (ZMod 13) loopLayers) (prod_mem_cells loopLayers_isWeb) :
        ends rootNegOne 0 ⟶ ends rootNegOne 0) = c • 𝟙 (ends rootNegOne 0) → c = -1 := by
  intro h
  have e : (PlanarWebCategory.homMk (layerProd (ZMod 13) loopLayers)
      (prod_mem_cells loopLayers_isWeb) : ends rootNegOne 0 ⟶ ends rootNegOne 0) =
      (-1 : ZMod 13) • 𝟙 (ends rootNegOne 0) := by
    refine (Hom₂.mk_eq_mk_iff.2 (mem_ideal_of_mem
      (R := PlanarWebCategory.allRelations (singleRelations rootNegOne)) (Or.inr ?_)
      (sub_mem (prod_mem_cells loopLayers_isWeb)
        (Submodule.smul_mem _ (-1 : ZMod 13) (one_mem_cells () _))))).trans
          (Hom₂.mk_smul _ (one_mem_cells () _))
    have h' := Relation.loop (v := rootNegOne)
    rwa [show power rootNegOne 10 + power rootNegOne 8 + power rootNegOne 2 + 1 +
      power rootNegOne (-2) + power rootNegOne (-8) + power rootNegOne (-10) =
        (-1 : ZMod 13) by decide] at h'
  by_contra hc
  have h0 : (c - -1) • 𝟙 (ends rootNegOne 0) = 0 := by
    rw [sub_smul, ← h, ← e, sub_self]
  obtain ⟨d, hd⟩ : ∃ d, d * (c - -1) = 1 := by
    clear h h0 e
    revert hc
    revert c
    decide
  refine id_ne_zero ?_
  rw [← one_smul (ZMod 13) (𝟙 (ends rootNegOne 0)), ← hd, mul_smul, h0, smul_zero]

open ThreeModel in
/-- With both strand types the spider imposes the value of a loop of a double strand, which is `-2`
at the square root `5` of `-1` in `ℤ/13`. -/
theorem doubleLoop_imposed_neg_one :
    layerProd (ZMod 13) doubleLoopLayers - (-2 : ZMod 13) • 1 ∈
      Spider.imposedBoth rootNegOne [] [] := by
  have h := FaceRelation.relation (v := rootNegOne) Relation.doubleLoop
  rwa [show power rootNegOne 18 + power rootNegOne 12 + power rootNegOne 10 + power rootNegOne 8 +
    power rootNegOne 6 + power rootNegOne 2 + 2 + power rootNegOne (-2) + power rootNegOne (-6) +
    power rootNegOne (-8) + power rootNegOne (-10) + power rootNegOne (-12) +
    power rootNegOne (-18) = (-2 : ZMod 13) by decide] at h

/-- With both strand types the spider imposes the expansion of a double edge. -/
theorem doubleEdge_imposed {a b : K} (ha : a * (power v 4 - 1 + power v (-4)) = 1)
    (hb : b * (power v 2 + 1 + power v (-2)) = 1) :
    layerProd K doubleEdgeLayers - embedSingle (doubleEdgeExpansion a b) ∈
      Spider.imposedBoth v (singleWord (strands 2)) (singleWord (strands 2)) :=
  .relation (Relation.doubleEdge a b ha hb)

/-- With both strand types the spider imposes that a face with one side and a double leg is zero. -/
theorem doubleMonogon_imposed :
    layerProd K (faceLayers [Strand.double]) ∈ Spider.imposedBoth v [] [Strand.double] :=
  FaceRelation.doubleMonogon

/-- At `q = 1` the spider imposes that a face with two sides and two double legs is `4` times a
double strand, also over `ℤ/7`. -/
theorem doubleBigon_imposed_one :
    layerProd (ZMod 7) (faceLayers [Strand.double, Strand.double]) -
        (4 : ZMod 7) • layerProd (ZMod 7) [([], .cup Strand.double, [])] ∈
      Spider.imposedBoth (1 : (ZMod 7)ˣ) [] [Strand.double, Strand.double] := by
  have h := FaceRelation.doubleBigon (v := (1 : (ZMod 7)ˣ))
  rwa [show power (1 : (ZMod 7)ˣ) 2 + 2 + power (1 : (ZMod 7)ˣ) (-2) = (4 : ZMod 7) by decide] at h

/-- A relation between webs of both strand types gives an equation in the spider on them. -/
theorem homMk_eq_both {s t : G2.Spider v} {m n : signature.Diagram K}
    {hm : m ∈ webSpan K s.word t.word} {hn : n ∈ webSpan K s.word t.word}
    (h : FaceRelation v s.word t.word (m - n)) :
    (PlanarWebCategory.homMk m hm : s ⟶ t) = PlanarWebCategory.homMk n hn :=
  Hom₂.mk_eq_mk_iff.2 (mem_ideal_of_mem
    (R := PlanarWebCategory.allRelations (faceRelations v)) (Or.inr h) (sub_mem hm hn))

/-- At every parameter a loop of a double strand is the source's value. -/
theorem doubleLoop_value :
    (PlanarWebCategory.homMk (layerProd K doubleLoopLayers)
          (prod_mem_cells doubleLoopLayers_isWeb) :
        bothEnds v [] ⟶ bothEnds v []) =
      (power v 18 + power v 12 + power v 10 + power v 8 + power v 6 + power v 2 + 2 +
        power v (-2) + power v (-6) + power v (-8) + power v (-10) + power v (-12) +
        power v (-18)) • 𝟙 (bothEnds v []) :=
  (homMk_eq_both v (hn := Submodule.smul_mem _ _ (one_mem_cells () _))
    (.relation Relation.doubleLoop)).trans (Hom₂.mk_smul _ (one_mem_cells () _))

/-- A face with one side and a double leg is zero in the spider. -/
theorem doubleMonogon_zero :
    (PlanarWebCategory.homMk (layerProd K (faceLayers [Strand.double]))
          (prod_mem_cells (faceLayers_isWeb _)) :
        bothEnds v [] ⟶ bothEnds v [Strand.double]) = 0 :=
  (homMk_eq_both v (hn := zero_mem _)
    (by rw [sub_zero]; exact FaceRelation.doubleMonogon)).trans Hom₂.mk_zero

/-- A face with two sides and two double legs is `q + 2 + q⁻¹` times a double strand in the
spider. -/
theorem doubleBigon_value
    (hc : signature.IsWeb [] [Strand.double, Strand.double] [([], .cup Strand.double, [])]) :
    (PlanarWebCategory.homMk (layerProd K (faceLayers [Strand.double, Strand.double]))
          (prod_mem_cells (faceLayers_isWeb _)) :
        bothEnds v [] ⟶ bothEnds v [Strand.double, Strand.double]) =
      (power v 2 + 2 + power v (-2)) • PlanarWebCategory.homMk _ (prod_mem_cells hc) :=
  (homMk_eq_both v (hn := Submodule.smul_mem _ _ (prod_mem_cells hc)) .doubleBigon).trans
    (Hom₂.mk_smul _ (prod_mem_cells hc))

/-- Only two of the relations have a double end: those of the monogon and of the bigon with double
legs. -/
theorem imposed_double_end_iff {s t : List signature.Colour} {m : signature.Diagram K}
    (hd : Strand.double ∈ s ++ t) : m ∈ Spider.imposedBoth v s t ↔ s = [] ∧
      (t = [Strand.double] ∧ m = layerProd K (faceLayers [Strand.double]) ∨
        t = [Strand.double, Strand.double] ∧
          m = layerProd K (faceLayers [Strand.double, Strand.double]) -
            (power v 2 + 2 + power v (-2)) • layerProd K [([], .cup Strand.double, [])]) := by
  constructor
  · intro hm
    have h : FaceRelation v s t m := hm
    cases h with
    | relation h =>
      have h' : Relation v s t m := h
      cases h' with
      | doubleMonogon => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
      | doubleBigon => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
      | _ => simp at hd
    | doubleMonogon => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    | doubleBigon => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact FaceRelation.doubleMonogon
    · exact FaceRelation.doubleBigon

open QuantumGroup in
/-- Representations force the two relations with double ends: a linear monoidal functor to
representations of `U_q(g₂)` on the webs modulo the relations that the source prints respects all
relations of the spider, if it sends a double strand to the module of dimension fourteen and the
vertex with a double leg not to zero. -/
theorem relations_forced {K : Type} [Field K] {q : Kˣ} [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]
    (F : PlanarWebCategory signature (relations q) ⥤
      Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2))) [F.Monoidal] [F.Linear K]
    [F.Additive] (hF : F.map (PlanarWebCategory.vertex _ (some 0)) ≠ 0)
    (e : F.obj ⟨[Strand.double]⟩ ≅ FurtherNotions.G2Fundamental.V₂ q) {s t : List signature.Colour}
    {m : signature.Diagram K} (h : m ∈ Spider.imposedBoth q s t) (hm : m ∈ webSpan K s t) :
    F.map (PlanarWebCategory.homMk (s := ⟨s⟩) (t := ⟨t⟩) m hm) = 0 :=
  FurtherNotions.G2Spider.map_faceRelation F hF e h hm

/-- The morphism of a face in the spider on both strand types. -/
def face (w : List Strand) : bothEnds v [] ⟶ bothEnds v w :=
  PlanarWebCategory.homMk (layerProd K (faceLayers w)) (prod_mem_cells (faceLayers_isWeb w))

open FurtherNotions.G2Spider in
/-- Further faces with double legs get values from the relations: where `q² - 1 + q⁻²`,
`q + 1 + q⁻¹` and `q + 2 + q⁻¹` are units, the bigon with one double leg and the triangle with two
are zero, and the triangle with one is `-(q + 1 + q⁻¹)` times a vertex. -/
theorem double_faces_value {a b k : K} (ha : a * (power v 4 - 1 + power v (-4)) = 1)
    (hb : b * (power v 2 + 1 + power v (-2)) = 1) (hk : k * (power v 2 + 2 + power v (-2)) = 1)
    (hv : signature.IsWeb [] [Strand.single, Strand.single, Strand.double]
      [([], .vertex (some 0), [])]) :
    face v [Strand.single, Strand.double] = 0 ∧
      face v [Strand.single, Strand.double, Strand.double] = 0 ∧
        face v [Strand.single, Strand.single, Strand.double] =
          (-(power v 2 + 1 + power v (-2))) • PlanarWebCategory.homMk _ (prod_mem_cells hv) :=
  ⟨(faceHom_eq _).symm.trans (faceHom_single_double ⟨ha, hb, hk⟩),
    (faceHom_eq _).symm.trans (faceHom_single_two_double ⟨ha, hb, hk⟩),
    (faceHom_eq _).symm.trans ((faceHom_two_single_double ⟨ha, hb, hk⟩).trans
      (congrArg (_ • ·) ((ofSlices_eq (runs_slicesOf hv)).trans
        (PlanarWebCategory.homMk_congr (congrArg _ (layersOf_slicesOf hv))))))⟩

/-- A double edge between two vertices is its expansion in single strands. -/
theorem doubleEdge_value {a b : K} (ha : a * (power v 4 - 1 + power v (-4)) = 1)
    (hb : b * (power v 2 + 1 + power v (-2)) = 1)
    (hm : embedSingle (doubleEdgeExpansion a b) ∈
      webSpan K (singleWord (strands 2)) (singleWord (strands 2))) :
    (PlanarWebCategory.homMk (layerProd K doubleEdgeLayers)
          (prod_mem_cells doubleEdgeLayers_isWeb) :
        bothEnds v (singleWord (strands 2)) ⟶ bothEnds v (singleWord (strands 2))) =
      PlanarWebCategory.homMk (embedSingle (doubleEdgeExpansion a b)) hm :=
  homMk_eq_both v (.relation (Relation.doubleEdge a b ha hb))

/-- The spider on single strands is part of the one on both strand types: an equation between
combinations of webs of single strands holds among all G2 webs modulo all their relations. -/
theorem equation_in_all_webs {s t : Spider v}
    {m n : singleSignature.Diagram K} (hm : m ∈ webSpan K s.word t.word)
    (hn : n ∈ webSpan K s.word t.word)
    (h : (PlanarWebCategory.homMk m hm : s ⟶ t) = PlanarWebCategory.homMk n hn) :
    (PlanarWebCategory.homMk (embedSingle m) (embedSingle_mem hm) :
        bothEnds v (singleWord s.word) ⟶ bothEnds v (singleWord t.word)) =
      PlanarWebCategory.homMk (embedSingle n) (embedSingle_mem hn) :=
  congrArg (spiderInclusion v).map h

/-- Conversely, where `q² - 1 + q⁻²`, `q + 1 + q⁻¹` and `q + 2 + q⁻¹` are units, an equation
between combinations of webs of single strands that holds among all webs holds in the spider. -/
theorem equation_from_all_webs {a b c : K} (ha : a * (power v 4 - 1 + power v (-4)) = 1)
    (hb : b * (power v 2 + 1 + power v (-2)) = 1) (hc : c * (power v 2 + 2 + power v (-2)) = 1)
    {s t : Spider v} {m n : singleSignature.Diagram K} (hm : m ∈ webSpan K s.word t.word)
    (hn : n ∈ webSpan K s.word t.word)
    (h : (PlanarWebCategory.homMk (embedSingle m) (embedSingle_mem hm) :
        bothEnds v (singleWord s.word) ⟶ bothEnds v (singleWord t.word)) =
      PlanarWebCategory.homMk (embedSingle n) (embedSingle_mem hn)) :
    (PlanarWebCategory.homMk m hm : s ⟶ t) = PlanarWebCategory.homMk n hn :=
  (Inverses.spiderInclusion_faithful ⟨ha, hb, hc⟩).map_injective h

/-- At a parameter that is no root of unity a loop of a double strand is not zero, so double strands
do not collapse. -/
theorem doubleLoop_ne_zero {F : Type} [Field F] (q : Fˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) :
    (PlanarWebCategory.homMk (layerProd F doubleLoopLayers)
          (prod_mem_cells doubleLoopLayers_isWeb) :
        bothEnds q [] ⟶ bothEnds q []) ≠ 0 := by
  have : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) := ⟨hq⟩
  obtain ⟨a, b, c, h⟩ := exists_inverses q hq
  rw [doubleLoop_value]
  refine smul_ne_zero (mul_ne_zero_iff.1 (doubleLoop_scalar_ne_zero q)).2 fun e => ?_
  refine id_strandsObj_zero_ne_zero q ((equation_from_all_webs q h.left h.right h.norm
    (s := ends q 0) (t := ends q 0) (m := 1) (n := 0) (one_mem_cells () _) (zero_mem _) ?_).trans
      Hom₂.mk_zero)
  exact (Hom₂.mk_congr (map_one _)).trans
    (e.trans ((Hom₂.mk_congr (map_zero _)).trans Hom₂.mk_zero).symm)

/-- At a parameter that is no root of unity a bigon with two double legs is a multiple of a double
strand only by `q + 2 + q⁻¹`. -/
theorem doubleBigon_scalar {F : Type} [Field F] (q : Fˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (c : F)
    (hc : signature.IsWeb [] [Strand.double, Strand.double] [([], .cup Strand.double, [])])
    (h : (PlanarWebCategory.homMk (layerProd F (faceLayers [Strand.double, Strand.double]))
          (prod_mem_cells (faceLayers_isWeb _)) :
        bothEnds q [] ⟶ bothEnds q [Strand.double, Strand.double]) =
      c • PlanarWebCategory.homMk _ (prod_mem_cells hc)) :
    c = power q 2 + 2 + power q (-2) := by
  have hd : signature.IsWeb [Strand.double, Strand.double] [] [([], .cap Strand.double, [])] := by
    repeat' constructor
  have e := congrArg (· ≫ (PlanarWebCategory.homMk _ (prod_mem_cells hd) :
    bothEnds q [Strand.double, Strand.double] ⟶ bothEnds q []))
      (h.symm.trans (doubleBigon_value q hc))
  have e' : (PlanarWebCategory.homMk _ (prod_mem_cells hc) :
      bothEnds q [] ⟶ bothEnds q [Strand.double, Strand.double]) ≫
        (PlanarWebCategory.homMk _ (prod_mem_cells hd) : _ ⟶ bothEnds q []) =
      PlanarWebCategory.homMk (layerProd F doubleLoopLayers)
        (prod_mem_cells doubleLoopLayers_isWeb) :=
    Hom₂.mk_congr (by simp [layerProd, doubleLoopLayers])
  simp only [Linear.smul_comp, e'] at e
  rw [← sub_eq_zero, ← sub_smul] at e
  exact sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_right (doubleLoop_ne_zero q hq))

/-- Every combination of webs of both strand types with single ends only, whatever double strands
it has inside, is a combination of webs of single strands modulo the source's relations, so
nothing with single ends is lost. -/
theorem single_ends_complete {a b : K} (ha : a * (power v 4 - 1 + power v (-4)) = 1)
    (hb : b * (power v 2 + 1 + power v (-2)) = 1) (s t : Spider v)
    (f : bothEnds v (singleWord s.word) ⟶ bothEnds v (singleWord t.word)) :
    ∃ (m : singleSignature.Diagram K) (hm : m ∈ webSpan K s.word t.word),
      f = PlanarWebCategory.homMk (embedSingle m) (embedSingle_mem hm) := by
  obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk f
  obtain ⟨m, hm, e⟩ := exists_embedSingle_eq ha hb hn
  exact ⟨m, hm, (e.mono (relations_le_faceRelations v)).mk_eq⟩

/-- Where `q² - 1 + q⁻²`, `q + 1 + q⁻¹` and `q + 2 + q⁻¹` are units, the non-elliptic webs of both
strand types span every web space, as the source says of its basis. -/
theorem nonElliptic_span_both {a b c : K} (ha : a * (power v 4 - 1 + power v (-4)) = 1)
    (hb : b * (power v 2 + 1 + power v (-2)) = 1) (hc : c * (power v 2 + 2 + power v (-2)) = 1)
    (s t : List signature.Colour) :
    Submodule.span K (Set.range fun x : {x : signature.WebClass s t // IsNonElliptic x} =>
      (PlanarWebCategory.ofWebClass x.1 : bothEnds v s ⟶ bothEnds v t)) = ⊤ :=
  FurtherNotions.G2Spider.span_nonElliptic_eq_top ⟨ha, hb, hc⟩ s t

/-- At a parameter that is no root of unity the spider is the full subcategory on single strands
of all G2 webs: the inclusion is full and faithful. -/
theorem fullSubcategory_of_not_root {F : Type} [Field F] (q : Fˣ)
    (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) :
    (spiderInclusion q).Full ∧ (spiderInclusion q).Faithful := by
  obtain ⟨a, b, c, h⟩ := exists_inverses q hq
  have := inclusion_full q h.left h.right
  exact ⟨inferInstance, h.spiderInclusion_faithful⟩

/-- The combination that replaces a double edge is killed by an arc and by a vertex, as the
projection of `V ⊗ V` onto the fourteen-dimensional module is. -/
theorem expansion_killed {a b : K} (ha : a * (power v 4 - 1 + power v (-4)) = 1)
    (hb : b * (power v 2 + 1 + power v (-2)) = 1)
    (hm : doubleEdgeExpansion a b ∈ webSpan K (strands 2) (strands 2))
    (h₁ : layerProd K [between 0 (.cup ()) 0] ∈ webSpan K (strands 0) (strands 2))
    (h₂ : layerProd K [between 0 (.vertex ()) 1, between 2 (.cap ()) 0] ∈
      webSpan K (strands 1) (strands 2)) :
    (PlanarWebCategory.homMk _ h₁ : ends v 0 ⟶ ends v 2) ≫
        (PlanarWebCategory.homMk _ hm : ends v 2 ⟶ ends v 2) = 0 ∧
      (PlanarWebCategory.homMk _ h₂ : ends v 1 ⟶ ends v 2) ≫
        (PlanarWebCategory.homMk _ hm : ends v 2 ⟶ ends v 2) = 0 := by
  have e : (PlanarWebCategory.homMk _ hm : ends v 2 ⟶ ends v 2) = (a * b) • doubleEdge v := by
    refine (homMk_expansion v a b).trans ?_
    rw [doubleEdge]
    match_scalars <;> grind
  rw [e, Linear.comp_smul, Linear.comp_smul]
  exact ⟨(congrArg _ (cup_doubleEdge v)).trans (smul_zero _),
    (congrArg _ (fork_doubleEdge v)).trans (smul_zero _)⟩

/-- The closed expansion of a double edge is `q + 2 + q⁻¹` times the source's value of a loop of
a double strand, although no relation of the spider mentions that loop. -/
theorem double_loop_follows {a b : K} (ha : a * (power v 4 - 1 + power v (-4)) = 1)
    (hb : b * (power v 2 + 1 + power v (-2)) = 1)
    (hm : doubleEdgeExpansion a b ∈ webSpan K (strands 2) (strands 2)) :
    closeStrands v (PlanarWebCategory.homMk (doubleEdgeExpansion a b) hm) =
      ((power v 2 + 2 + power v (-2)) *
        (power v 18 + power v 12 + power v 10 + power v 8 + power v 6 + power v 2 + 2 +
          power v (-2) + power v (-6) + power v (-8) + power v (-10) + power v (-12) +
          power v (-18))) • 𝟙 (ends v 0) :=
  closeStrands_expansion ha hb

/-- At `q = 1` over `ℚ` a loop of a double strand is `14`: the closed expansion is `4 * 14`. -/
theorem double_loop_fourteen
    (hm : doubleEdgeExpansion (1 : ℚ) (1 / 3) ∈ webSpan ℚ (strands 2) (strands 2)) :
    closeStrands (1 : ℚˣ) (PlanarWebCategory.homMk (doubleEdgeExpansion (1 : ℚ) (1 / 3)) hm) =
      ((4 * 14 : ℚ)) • 𝟙 (ends (1 : ℚˣ) 0) :=
  (double_loop_follows (1 : ℚˣ) (by simp [power]) (by simp [power]; norm_num) hm).trans
    (congrArg (· • _) (by simp [power]; norm_num))

/-- At a parameter that is no root of unity the empty web and the vertex are not zero. -/
theorem ne_zero_of_not_root {F : Type} [Field F] (q : Fˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) :
    𝟙 (ends q 0) ≠ 0 ∧ PlanarWebCategory.vertex (singleRelations q) () ≠ 0 := by
  have : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) := ⟨hq⟩
  refine ⟨id_strandsObj_zero_ne_zero q, fun h => ?_⟩
  have := (interpretation q).additive
  exact map_vertex_ne_zero q (by rw [h]; exact (interpretation q).functor.map_zero _ _)

/-- So at such a parameter a loop has the source's value and no other. -/
theorem loop_unique_of_not_root {F : Type} [Field F] (q : Fˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (c : F) (h : (PlanarWebCategory.homMk (layerProd F loopLayers)
      (prod_mem_cells loopLayers_isWeb) : ends q 0 ⟶ ends q 0) = c • 𝟙 (ends q 0)) :
    c = power q 10 + power q 8 + power q 2 + 1 + power q (-2) + power q (-8) + power q (-10) :=
  smul_left_injective F (ne_zero_of_not_root q hq).1 (h.symm.trans (loop_value q))

/-- At a parameter that is no root of unity the web space of `k` ends has as many dimensions as
there are non-elliptic webs. -/
theorem finrank_webSpace {F : Type} [Field F] (q : Fˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (k : ℕ) : Module.finrank F (ends q 0 ⟶ ends q k) =
      Nat.card {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c} := by
  have : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) := ⟨hq⟩
  have := finite_nonElliptic k
  cases nonempty_fintype {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c}
  obtain ⟨-, hli⟩ := bijective_and_linearIndependent_of_card_le q k (card_nonElliptic_le k)
  show Module.finrank F ((⟨[]⟩ : Spider q) ⟶ ⟨strands k⟩) = _
  rw [Module.finrank_eq_card_basis
    (Module.Basis.mk hli (span_nonElliptic_eq_top q [] (strands k)).ge), Nat.card_eq_fintype_card]

/-- With `k = 0, …, 6` ends the dimensions are those of the invariants of the seven-dimensional
module, `1, 0, 1, 1, 4, 10, 35`. -/
theorem finrank_webSpace_values {F : Type} [Field F] (q : Fˣ)
    (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) :
    (List.range 7).map (fun k => Module.finrank F (ends q 0 ⟶ ends q k)) =
      [1, 0, 1, 1, 4, 10, 35] := by
  simp only [finrank_webSpace q hq]
  exact SignatureSanity.card_nonElliptic_values

open ThreeModel in
/-- The two crossingless pairings of four ends, both non-elliptic, are independent. -/
theorem pairings_independent (a b : ZMod 13)
    (h₁ : singleSignature.IsWeb [] (strands 4) [between 0 (.cup ()) 0, between 2 (.cup ()) 0])
    (h₂ : singleSignature.IsWeb [] (strands 4) [between 0 (.cup ()) 0, between 1 (.cup ()) 1])
    (h : (PlanarWebCategory.homMk
        (a • layerProd (ZMod 13) [between 0 (.cup ()) 0, between 2 (.cup ()) 0] +
          b • layerProd (ZMod 13) [between 0 (.cup ()) 0, between 1 (.cup ()) 1])
        (add_mem (Submodule.smul_mem _ a (prod_mem_cells h₁))
          (Submodule.smul_mem _ b (prod_mem_cells h₂))) :
        ends rootNegOne 0 ⟶ ends rootNegOne 4) = 0) : a = 0 ∧ b = 0 := by
  have := PlanarWebCategory.stateOp_eq_of_homMk_eq threeModel
    (fun _ _ _ hρ _ _ hs => three_vanishes hρ hs) (hn := zero_mem _)
    (h.trans Hom₂.mk_zero.symm) (σ := ([] : List (Fin 3))) List.Forall₂.nil
  rw [map_zero, LinearMap.zero_apply, show threeModel.loc = StateSum.locOf threeValue from rfl,
    map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    layerProd, layerProd, StateSum.stateOp_prod, StateSum.stateOp_prod] at this
  have key : ∀ o : List (Fin 3),
      a * StateSum.coeffOf (StateSum.evalLayers threeValue
          [between 0 (.cup ()) 0, between 2 (.cup ()) 0] []) o +
        b * StateSum.coeffOf (StateSum.evalLayers threeValue
          [between 0 (.cup ()) 0, between 1 (.cup ()) 1] []) o = 0 := fun o => by
    simpa [StateSum.toFinsupp_apply] using DFunLike.congr_fun this o
  refine ⟨?_, ?_⟩
  · have e := key [0, 2, 1, 1]
    clear this key h
    revert e a b
    decide
  · have e := key [1, 0, 2, 1]
    clear this key h
    revert e a b
    decide

/-- The pentagon with single legs is elliptic: at every parameter it is a combination of webs with
fewer vertices. -/
theorem pentagon_reduced : ∃ g ∈ fewVertices K 5 5, ∃ hg : g ∈ webSpan K [] (strands 5),
    (PlanarWebCategory.homMk (layerProd K (polygonLayers 3))
        (prod_mem_cells (polygonLayers_isWeb 2)) : ends v 0 ⟶ ends v 5) =
      PlanarWebCategory.homMk g hg := by
  obtain ⟨-, ⟨⟩, -⟩ | ⟨g, hg, hr⟩ := exists_fewer v (Elliptic.polygon 2)
  exact ⟨g, hg, fewer_le hg, homMk_eq v hr⟩

/-- The pentagon with one double leg is flat and not elliptic: at a parameter that is no root of
unity it is no combination of webs with fewer vertices in which that leg is the only double
strand. -/
theorem flatPentagon_not_reduced {F : Type} [Field F] (q : Fˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    {g : singleSignature.Diagram F} (hg : g ∈ fewVertices F 6 4) :
    (PlanarWebCategory.homMk (layerProd F (faceLayers flatLegs))
        (prod_mem_cells (faceLayers_isWeb flatLegs)) :
      bothEnds q [] ⟶ bothEnds q flatLegs) ≠
        PlanarWebCategory.homMk (joinMiddle g) (joinMiddle_mem (fewer_le hg)) :=
  fun e => flatPentagon_notMem q hq hg (Hom₂.mk_eq_mk_iff.1 e)

end Skein.G2.SpiderSanity
