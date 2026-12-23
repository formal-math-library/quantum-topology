/-
Checks of the G2 spider.
-/
import Canon.Skein.Spider.G2Spider
import Canon.Lemmas.WebCategory.Invariants
import Canon.Lemmas.Skein.Spider.G2.SingleRelations
import Canon.Lemmas.Skein.Spider.G2.ThreeModel
import Canon.Lemmas.Skein.Spider.G2.DoubleEdgeNonzero
import Canon.Lemmas.Skein.Spider.G2.Hexagon
import Canon.Lemmas.Skein.Spider.G2.Interpretation
import Canon.Lemmas.Skein.Spider.G2.Spanning
import Canon.Lemmas.FurtherTheory.G2Spider.Faces
import Canon.Lemmas.FurtherTheory.G2Spider.LegModel
import Canon.Lemmas.FurtherNotions.G2Spider.BothSpanning
import Canon.Lemmas.FurtherNotions.G2Spider.DoubleEnds
import Canon.Skein.Spider.G2Signature.Sanity
import Mathlib.Data.ZMod.Basic

/-!
# The G2 spider: relations, a model and basis webs

The relations are imposed with the source's coefficients.  Over `ℤ/13` at a square root `q = 5` of
`-1`, where no coefficient vanishes, the six on single strands hold for invariant tensors on a
three-dimensional space with a non-zero vertex, so neither the spider nor its vertex is zero.  At a
parameter that is no root of unity the invariant tensors of the seven-dimensional module show that
the loop, bigon, triangle and square can have no other values in the spider.  The single strands
that replace a double edge die under a cap and under a vertex.

The empty web and a single vertex are non-elliptic; the loop and the faces with at most five sides
are not.  The hexagon is non-elliptic, and elliptic pictures are found between strands and above
vertices.  The non-elliptic webs of single strands with up to six ends are
`1, 0, 1, 1, 4, 10, 35`; with no ends the empty web is the only one, with two ends the arc.

On webs of both kinds of strands the formal angles make every flat face non-elliptic, such as the
pentagon with one double leg.  Double strands may end at the boundary there, but not run between
vertices.  A web of single strands is non-elliptic exactly when it is so among the webs of both
kinds, and a web of both kinds without a double strand is non-elliptic exactly when it comes from a
non-elliptic web of single strands, of which there is one only.

The relations between webs with single ends give no value to a face with double legs, and the one
with one side need not be zero modulo these.  Once the two smallest of these faces have the values
that representations give them, the non-elliptic webs of both kinds of strands span all webs, and no
combination of webs with one end, a double one, survives.
-/

namespace Skein.G2.Sanity

universe u

open CategoryTheory PresentedBicategory PlanarWebSignature ThreeModel

variable {K : Type} [CommRing K] (v : Kˣ)

/-- The loop and the monogon relations. -/
theorem loop_monogon_mem :
    (embedSingle (layerProd K [between 0 (.cup ()) 0, between 0 (.cap ()) 0] -
        (power v 10 + power v 8 + power v 2 + 1 + power v (-2) + power v (-8) + power v (-10)) •
          1) ∈ relations v [] []) ∧
      embedSingle (layerProd K [between 0 (.vertex ()) 0, between 0 (.cap ()) 1]) ∈
        relations v [] (singleWord (strands 1)) :=
  ⟨Relation.loop, Relation.monogon⟩

/-- A member of the relations vanishes in the spider. -/
theorem homMk_eq_of_relation {s t : Spider v} {m n : singleSignature.Diagram K}
    {hm : m ∈ webSpan K s.word t.word} {hn : n ∈ webSpan K s.word t.word}
    (h : m - n ∈ singleRelations v s.word t.word) :
    (PlanarWebCategory.homMk m hm : s ⟶ t) = PlanarWebCategory.homMk n hn :=
  Hom₂.mk_eq_mk_iff.2 (mem_ideal_of_mem (R := PlanarWebCategory.allRelations (singleRelations v))
    (Or.inr h) (sub_mem hm hn))

/-- The only relation of single strands on one leg is the monogon. -/
theorem relation_one_iff {m : singleSignature.Diagram K} (hm : m ≠ 0) :
    m ∈ singleRelations v [] [()] ↔ m = layerProd K monogonLayers := by
  refine ⟨fun h => ?_, fun h => h ▸ Relation.monogon⟩
  exact (singleRelations_induction (P := fun x y m => x = [] → y = [()] → m = 0 ∨
    m = layerProd K monogonLayers) h (fun _ _ _ _ => .inl rfl) (fun _ h => nomatch h)
    (fun _ _ => .inr rfl) (fun h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun _ h => nomatch h) rfl rfl).resolve_left hm

/-- The bigon and the pentagon are among the relations on single strands. -/
theorem singleRelations_mem :
    layerProd K bigonLayers +
        (power v 6 + power v 4 + power v 2 + power v (-2) + power v (-4) + power v (-6)) • 1 ∈
      singleRelations v (strands 1) (strands 1) ∧
    layerProd K (polygonLayers 3) - ∑ i ∈ Finset.range 5,
        (rotated 5)^[i] (layerProd K fiveTreeLayers - layerProd K strandVertexLayers) ∈
      singleRelations v [] (strands 5) :=
  ⟨Relation.bigon, Relation.pentagon⟩

/-- In the spider a loop is its value times the empty web. -/
theorem loop_value :
    (PlanarWebCategory.homMk (layerProd K loopLayers) (prod_mem_cells loopLayers_isWeb) :
        (⟨[]⟩ : Spider v) ⟶ ⟨[]⟩) =
      (power v 10 + power v 8 + power v 2 + 1 + power v (-2) + power v (-8) + power v (-10)) •
        𝟙 (⟨[]⟩ : Spider v) :=
  (homMk_eq_of_relation v (hn := Submodule.smul_mem _ _ (one_mem_cells () _)) Relation.loop).trans
    (Hom₂.mk_smul _ (one_mem_cells () _))

/-- In the spider a bigon is its value times a strand. -/
theorem bigon_value :
    (PlanarWebCategory.homMk (layerProd K bigonLayers) (prod_mem_cells bigonLayers_isWeb) :
        (⟨strands 1⟩ : Spider v) ⟶ ⟨strands 1⟩) =
      (-(power v 6 + power v 4 + power v 2 + power v (-2) + power v (-4) + power v (-6))) •
        𝟙 (⟨strands 1⟩ : Spider v) :=
  (homMk_eq_of_relation v (hn := Submodule.smul_mem _ _ (one_mem_cells () _))
    (by rw [neg_smul, sub_neg_eq_add]; exact Relation.bigon)).trans
      (Hom₂.mk_smul _ (one_mem_cells () _))

/-- In the spider a square is the combination of the two trees and the two pairings. -/
theorem square_value {n : singleSignature.Diagram K}
    (hn : n = -((power v 2 + power v (-2)) •
        (layerProd K treeLayers + rotated 4 (layerProd K treeLayers))) +
      (power v 2 + 1 + power v (-2)) •
        (layerProd K [between 0 (.cup ()) 0, between 2 (.cup ()) 0] +
          layerProd K [between 0 (.cup ()) 0, between 1 (.cup ()) 1]))
    (hw : n ∈ webSpan K [] (strands 4)) :
    (PlanarWebCategory.homMk (layerProd K (polygonLayers 2))
        (prod_mem_cells (polygonLayers_isWeb 1)) : (⟨[]⟩ : Spider v) ⟶ ⟨strands 4⟩) =
      PlanarWebCategory.homMk n hw := by
  refine homMk_eq_of_relation v ?_
  have e : layerProd K (polygonLayers 2) - n = layerProd K (polygonLayers 2) +
      (power v 2 + power v (-2)) •
        (layerProd K treeLayers + rotated 4 (layerProd K treeLayers)) -
      (power v 2 + 1 + power v (-2)) •
        (layerProd K [between 0 (.cup ()) 0, between 2 (.cup ()) 0] +
          layerProd K [between 0 (.cup ()) 0, between 1 (.cup ()) 1]) := by
    rw [hn]; abel
  rw [e]
  exact Relation.square

/-- In the spider a pentagon is the sum of the five trees minus the five strands beside
vertices. -/
theorem pentagon_value {n : singleSignature.Diagram K}
    (hn : n = ∑ i ∈ Finset.range 5,
        (rotated 5)^[i] (layerProd K fiveTreeLayers - layerProd K strandVertexLayers))
    (hw : n ∈ webSpan K [] (strands 5)) :
    (PlanarWebCategory.homMk (layerProd K (polygonLayers 3))
        (prod_mem_cells (polygonLayers_isWeb 2)) : (⟨[]⟩ : Spider v) ⟶ ⟨strands 5⟩) =
      PlanarWebCategory.homMk n hw := by
  subst hn
  exact homMk_eq_of_relation v Relation.pentagon

/-- A relation of `q` is one of `q⁻¹` and of `-v`: the choices of a square root and of an
orientation of the parameter are harmless. -/
theorem relation_inv_neg {s t : List signature.Colour} {m : signature.Diagram K}
    (h : Relation v s t m) : Relation v⁻¹ s t m ∧ Relation (-v) s t m := by
  have hi : ∀ a : ℤ, power v⁻¹ a = power v (-a) := fun a => by simp [power, zpow_neg]
  have hn : ∀ a : ℤ, Even a → power (-v) a = power v a := fun a ha => by
    obtain ⟨b, rfl⟩ := ha
    simp [power, zpow_add, ← mul_zpow]
  have hi' : power v 2 + 2 + power v (-2) = power v⁻¹ 2 + 2 + power v⁻¹ (-2) := by
    rw [hi, hi, neg_neg]
    ring
  have hn' : power v 2 + 2 + power v (-2) = power (-v) 2 + 2 + power (-v) (-2) := by
    rw [hn 2 (by decide), hn (-2) (by decide)]
  cases h
  case loop =>
    constructor
    · convert Relation.loop (v := v⁻¹) using 4
      simp only [hi, neg_neg]
      ring
    · convert Relation.loop (v := -v) using 4
      simp [hn 10 (by decide), hn 8 (by decide), hn 2 (by decide), hn (-2) (by decide),
        hn (-8) (by decide), hn (-10) (by decide)]
  case monogon => exact ⟨Relation.monogon, Relation.monogon⟩
  case bigon =>
    constructor
    · convert Relation.bigon (v := v⁻¹) using 4
      simp only [hi, neg_neg]
      ring
    · convert Relation.bigon (v := -v) using 4
      simp [hn 6 (by decide), hn 4 (by decide), hn 2 (by decide), hn (-2) (by decide),
        hn (-4) (by decide), hn (-6) (by decide)]
  case triangle =>
    constructor
    · convert Relation.triangle (v := v⁻¹) using 4
      simp only [hi, neg_neg]
      ring
    · convert Relation.triangle (v := -v) using 4
      simp [hn 4 (by decide), hn (-4) (by decide)]
  case square =>
    constructor
    · convert Relation.square (v := v⁻¹) using 2
      simp only [hi, neg_neg]
      rw [add_comm (power v (-2)) (power v 2),
        show power v (-2) + 1 + power v 2 = power v 2 + 1 + power v (-2) by ring]
    · convert Relation.square (v := -v) using 2
      simp [hn 2 (by decide), hn (-2) (by decide)]
  case pentagon => exact ⟨Relation.pentagon, Relation.pentagon⟩
  case doubleLoop =>
    refine ⟨?_, ?_⟩
    · convert Relation.doubleLoop (v := v⁻¹) using 3; simp only [hi, neg_neg]; ring
    · convert Relation.doubleLoop (v := -v) using 3
      simp [hn 18 (by decide), hn 12 (by decide), hn 10 (by decide), hn 8 (by decide),
        hn 6 (by decide), hn 2 (by decide), hn (-2) (by decide), hn (-6) (by decide),
        hn (-8) (by decide), hn (-10) (by decide), hn (-12) (by decide), hn (-18) (by decide)]
  case doubleEdge a b ha hb =>
    refine ⟨Relation.doubleEdge a b ?_ ?_, Relation.doubleEdge a b ?_ ?_⟩
    · simp only [hi, neg_neg]; linear_combination ha
    · simp only [hi, neg_neg]; linear_combination hb
    · rwa [hn 4 (by decide), hn (-4) (by decide)]
    · rwa [hn 2 (by decide), hn (-2) (by decide)]
  all_goals first | exact ⟨by constructor, by constructor⟩ |
    exact ⟨by rw [hi']; constructor, by rw [hn']; constructor⟩

/-- The relations see the parameter only up to sign and inversion. -/
theorem relations_inv_neg : relations v⁻¹ = relations v ∧ relations (-v) = relations v := by
  refine ⟨?_, ?_⟩ <;> ext s t m
  · exact ⟨fun h => inv_inv v ▸ (relation_inv_neg v⁻¹ h).1, fun h => (relation_inv_neg v h).1⟩
  · exact ⟨fun h => neg_neg v ▸ (relation_inv_neg (-v) h).2, fun h => (relation_inv_neg v h).2⟩

/-- No face with six sides and no pair of strands is evaluated in the spider. -/
theorem relations_six_two_empty {m : singleSignature.Diagram K} :
    (m ∈ singleRelations v [] (strands 6) → m = 0) ∧
      (m ∈ singleRelations v (strands 2) (strands 2) → m = 0) :=
  ⟨fun h => singleRelations_induction (P := fun _ y m => y = strands 6 → m = 0) h
      (fun _ _ _ => rfl) (nomatch ·) (nomatch ·) (nomatch ·) (nomatch ·) (nomatch ·) (nomatch ·)
      rfl,
    fun h => singleRelations_induction (P := fun x y m => x = strands 2 → y = strands 2 → m = 0) h
      (fun _ _ _ _ => rfl) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)
      (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) rfl rfl⟩

/-- In the spider a monogon is zero. -/
theorem monogon_value :
    (PlanarWebCategory.homMk (layerProd K monogonLayers) (prod_mem_cells monogonLayers_isWeb) :
        (⟨[]⟩ : Spider v) ⟶ ⟨strands 1⟩) = 0 := by
  refine (homMk_eq_of_relation v (hn := zero_mem _) ?_).trans Hom₂.mk_zero
  rw [sub_zero]
  exact Relation.monogon

/-- The bigon relation. -/
theorem bigon_mem :
    embedSingle (layerProd K bigonLayers +
        (power v 6 + power v 4 + power v 2 + power v (-2) + power v (-4) + power v (-6)) • 1) ∈
      relations v (singleWord (strands 1)) (singleWord (strands 1)) :=
  Relation.bigon

/-- The triangle relation. -/
theorem triangle_mem :
    embedSingle (layerProd K (polygonLayers 1) -
        (power v 4 + 1 + power v (-4)) • layerProd K [between 0 (.vertex ()) 0]) ∈
      relations v [] (singleWord (strands 3)) :=
  Relation.triangle

/-- The square relation. -/
theorem square_mem :
    embedSingle (layerProd K (polygonLayers 2) +
          (power v 2 + power v (-2)) •
            (layerProd K treeLayers + rotated 4 (layerProd K treeLayers)) -
        (power v 2 + 1 + power v (-2)) •
          (layerProd K [between 0 (.cup ()) 0, between 2 (.cup ()) 0] +
            layerProd K [between 0 (.cup ()) 0, between 1 (.cup ()) 1])) ∈
      relations v [] (singleWord (strands 4)) :=
  Relation.square

/-- The pentagon relation: five trees minus the five strands beside vertices. -/
theorem pentagon_mem :
    embedSingle (layerProd K (polygonLayers 3) - ∑ i ∈ Finset.range 5,
        (rotated 5)^[i] (layerProd K fiveTreeLayers - layerProd K strandVertexLayers)) ∈
      relations v [] (singleWord (strands 5)) :=
  Relation.pentagon

/-- A face with `m + 2` sides has `m + 2` vertices, and the two trees have two and three. -/
theorem vertex_numbers :
    (∀ m : Fin 3, vertexCount (polygonLayers (m.1 + 1)) = m.1 + 3) ∧
      vertexCount monogonLayers = 1 ∧ vertexCount bigonLayers = 2 ∧
        vertexCount treeLayers = 2 ∧ vertexCount fiveTreeLayers = 3 ∧
          vertexCount strandVertexLayers = 1 := by
  decide

/-- The trees and the strand beside a vertex are webs with four and five legs. -/
theorem right_sides_isWeb :
    singleSignature.IsWeb [] (strands 4) treeLayers ∧
      singleSignature.IsWeb [] (strands 5) fiveTreeLayers ∧
        singleSignature.IsWeb [] (strands 5) strandVertexLayers := by
  refine ⟨?_, ?_, ?_⟩ <;> (repeat' constructor)

/-- At a parameter that is no root of unity a value of a picture in the spider is the one that
the relations give, when the state model does not kill what it multiplies. -/
theorem scalar_eq {K : Type} [Field K] (q : Kˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    {s t : Spider q} {a P : singleSignature.Diagram K} {c b : K}
    {ha : a ∈ webSpan K s.word t.word} {hcP : c • P ∈ webSpan K s.word t.word}
    (h : (PlanarWebCategory.homMk a ha : s ⟶ t) = PlanarWebCategory.homMk (c • P) hcP)
    (hP : P ∈ webSpan K s.word t.word) (hb : a - b • P ∈ singleRelations q s.word t.word)
    (σ o : List Label) (hσ : σ.length = s.word.length)
    (hne : stateOp (model q).loc P (Finsupp.single σ 1) o ≠ 0) : c = b := by
  have : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) := ⟨hq⟩
  have hσ' := (mem_states_iff q).2 hσ
  have e₁ := PlanarWebCategory.stateOp_eq_of_homMk_eq (model q) (fun x y ρ hρ hm u hu => by
    rcases hρ with ⟨d, d', hd, rfl⟩ | hρ
    · rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      exact stateOp_isotopyMove q hd hu
    · exact stateOp_relation q hρ hm hu) h hσ'
  have e₂ := stateOp_relation q hb (sub_mem ha (Submodule.smul_mem _ _ hP)) hσ'
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, e₁] at e₂
  have e₃ := DFunLike.congr_fun e₂ o
  simp only [map_smul, LinearMap.smul_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at e₃
  exact mul_right_cancel₀ hne e₃

/-- At a parameter that is no root of unity a loop is a multiple of the empty web only by
`[2][7][12]/([4][6])`. -/
theorem loop_scalar {K : Type} [Field K] (q : Kˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (c : K)
    (h : (PlanarWebCategory.homMk (layerProd K loopLayers) (prod_mem_cells loopLayers_isWeb) :
        (⟨[]⟩ : Spider q) ⟶ ⟨[]⟩) = c • 𝟙 (⟨[]⟩ : Spider q)) :
    c = power q 10 + power q 8 + power q 2 + 1 + power q (-2) + power q (-8) + power q (-10) :=
  scalar_eq q hq (h.trans (Hom₂.mk_smul _ (one_mem_cells () _)).symm) (one_mem_cells () _)
    Relation.loop [] [] rfl (by simp [stateOp_one])

/-- At a parameter that is no root of unity a bigon is a multiple of a strand only by
`-[3][8]/[4]`. -/
theorem bigon_scalar {K : Type} [Field K] (q : Kˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (c : K)
    (h : (PlanarWebCategory.homMk (layerProd K bigonLayers) (prod_mem_cells bigonLayers_isWeb) :
        (⟨strands 1⟩ : Spider q) ⟶ ⟨strands 1⟩) = c • 𝟙 (⟨strands 1⟩ : Spider q)) :
    c = -(power q 6 + power q 4 + power q 2 + power q (-2) + power q (-4) + power q (-6)) :=
  scalar_eq q hq (h.trans (Hom₂.mk_smul _ (one_mem_cells () _)).symm) (one_mem_cells () _)
    (by rw [neg_smul, sub_neg_eq_add]; exact Relation.bigon) [0] [0] rfl (by simp [stateOp_one])

/-- At a parameter that is no root of unity a triangle is a multiple of a vertex only by
`[6]/[2]`. -/
theorem triangle_scalar {K : Type} [Field K] (q : Kˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (c : K)
    (hv : singleSignature.IsWeb [] (strands 3) [between 0 (.vertex ()) 0])
    (h : (PlanarWebCategory.homMk (layerProd K (polygonLayers 1))
          (prod_mem_cells (polygonLayers_isWeb 0)) : (⟨[]⟩ : Spider q) ⟶ ⟨strands 3⟩) =
        PlanarWebCategory.homMk (c • layerProd K [between 0 (.vertex ()) 0])
          (Submodule.smul_mem _ c (prod_mem_cells hv))) :
    c = power q 4 + 1 + power q (-4) := by
  have : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) := ⟨hq⟩
  refine scalar_eq q hq h (prod_mem_cells hv) Relation.triangle [] [6, 3, 0] rfl ?_
  rw [stateOp_layerProd, vec_apply]
  simp [evalWith, pieceList, vertexList, B2.Mono.eval_mul q (qInt_two_ne_zero q), B2.Mono.eval_mk,
    qInt_two_ne_zero]

/-- At a parameter that is no root of unity the two pairings enter a square only with the
coefficient `q² + 1 + q⁻²`. -/
theorem square_scalar {K : Type} [Field K] (q : Kˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (c : K)
    (ha : layerProd K (polygonLayers 2) + (power q 2 + power q (-2)) •
        (layerProd K treeLayers + rotated 4 (layerProd K treeLayers)) ∈ webSpan K [] (strands 4))
    (hP : layerProd K [between 0 (.cup ()) 0, between 2 (.cup ()) 0] +
        layerProd K [between 0 (.cup ()) 0, between 1 (.cup ()) 1] ∈ webSpan K [] (strands 4))
    (h : (PlanarWebCategory.homMk _ ha : (⟨[]⟩ : Spider q) ⟶ ⟨strands 4⟩) =
        PlanarWebCategory.homMk (c • (layerProd K [between 0 (.cup ()) 0, between 2 (.cup ()) 0] +
          layerProd K [between 0 (.cup ()) 0, between 1 (.cup ()) 1]))
          (Submodule.smul_mem _ c hP)) :
    c = power q 2 + 1 + power q (-2) := by
  have : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) := ⟨hq⟩
  refine scalar_eq q hq h hP Relation.square [] [6, 0, 5, 1] rfl ?_
  rw [map_add, LinearMap.add_apply, Finsupp.add_apply, stateOp_layerProd, stateOp_layerProd,
    vec_apply, vec_apply]
  simp [evalWith, pieceList, cupList, B2.Mono.eval_mul q (qInt_two_ne_zero q), B2.Mono.eval_mk,
    qInt_two_ne_zero]

/-- At a parameter that is no root of unity the vertex is not zero in the spider. -/
theorem vertex_ne_zero_of_not_root {K : Type} [Field K] (q : Kˣ)
    (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) :
    PlanarWebCategory.vertex (singleRelations q) () ≠ 0 := by
  have : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) := ⟨hq⟩
  intro h
  have := (interpretation q).additive
  exact map_vertex_ne_zero q (by rw [h]; exact (interpretation q).functor.map_zero _ _)

/-- The right side of the pentagon relation is a combination of webs on five legs. -/
theorem pentagon_right_mem : ∑ i ∈ Finset.range 5, (rotated 5)^[i]
    (layerProd K fiveTreeLayers - layerProd K strandVertexLayers) ∈ webSpan K [] (strands 5) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  interval_cases i <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, rotated_sub,
      rotated_layerProd] <;>
    refine sub_mem (prod_mem_cells ?_) (prod_mem_cells ?_) <;>
    repeat' constructor

/-- Isotopy and all six relations hold in the three-dimensional model at a square root of `-1`. -/
theorem three_vanishes {x y : List singleSignature.Colour} {ρ : singleSignature.Diagram (ZMod 13)}
    (hρ : ρ ∈ singleSignature.isotopyRelations (ZMod 13) x y ∪ singleRelations rootNegOne x y)
    {s : List (Fin 3)} (hs : s ∈ threeModel.states x) :
    stateOp threeModel.loc ρ (Finsupp.single s 1) = 0 :=
  ThreeModel.three_vanishes hρ hs

/-- Straight strands are not zero. -/
theorem id_ne_zero : 𝟙 (⟨[]⟩ : Spider rootNegOne) ≠ 0 := by
  intro h
  have := PlanarWebCategory.stateOp_eq_of_homMk_eq threeModel
    (fun _ _ _ hρ _ _ hs => three_vanishes hρ hs) (m := 1) (n := 0)
    (hm := one_mem_cells () _) (hn := zero_mem _) (h.trans Hom₂.mk_zero.symm)
    (σ := ([] : List (Fin 3))) List.Forall₂.nil
  rw [stateOp_one, map_zero] at this
  have h₀ := DFunLike.congr_fun this []
  simp at h₀
  exact absurd h₀ (by decide)

/-- A single vertex is not zero in the spider. -/
theorem vertex_ne_zero (hv : singleSignature.IsWeb [] (strands 3) [between 0 (.vertex ()) 0]) :
    (PlanarWebCategory.homMk (layerProd (ZMod 13) [between 0 (.vertex ()) 0]) (prod_mem_cells hv) :
        (⟨[]⟩ : Spider rootNegOne) ⟶ ⟨strands 3⟩) ≠ 0 := by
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

/-- With the other overall sign on its right side the five-sided face has no value in the spider:
at `v = 5` in `ℤ/13` the pentagon is not the five strands beside vertices minus the five trees. -/
theorem pentagon_sign {n : singleSignature.Diagram (ZMod 13)}
    (hn : n = ∑ i ∈ Finset.range 5, (rotated 5)^[i] (layerProd (ZMod 13) fiveTreeLayers -
      layerProd (ZMod 13) strandVertexLayers))
    (hw : n ∈ webSpan (ZMod 13) [] (strands 5)) :
    (PlanarWebCategory.homMk (layerProd (ZMod 13) (polygonLayers 3))
        (prod_mem_cells (polygonLayers_isWeb 2)) : (⟨[]⟩ : Spider rootNegOne) ⟶ ⟨strands 5⟩) ≠
      PlanarWebCategory.homMk (-n) (neg_mem hw) := by
  intro h
  have e := PlanarWebCategory.stateOp_eq_of_homMk_eq threeModel
    (fun _ _ _ hρ _ _ hs => three_vanishes hρ hs) h
    (σ := ([] : List (Fin 3))) List.Forall₂.nil
  have e' := PlanarWebCategory.stateOp_eq_of_homMk_eq threeModel
    (fun _ _ _ hρ _ _ hs => three_vanishes hρ hs) (pentagon_value rootNegOne hn hw)
    (σ := ([] : List (Fin 3))) List.Forall₂.nil
  rw [map_neg, LinearMap.neg_apply, ← e'] at e
  have e₁ : stateOp threeModel.loc (layerProd (ZMod 13) (polygonLayers 3))
      (Finsupp.single [] 1) [1, 1, 1, 1, 1] = 4 := by
    rw [show threeModel.loc = StateSum.locOf threeValue from rfl, layerProd,
      StateSum.stateOp_prod, StateSum.toFinsupp_apply]
    decide +kernel
  have e₂ := DFunLike.congr_fun e [1, 1, 1, 1, 1]
  rw [Finsupp.neg_apply, e₁] at e₂
  exact absurd e₂ (by decide)

/-- The vertex has three legs. -/
theorem legs_length (w : singleSignature.Vertex) :
    (singleSignature.legs w).length ∈ [1, 2, 3, 4] := by
  simp

/-- The parity state sums of the loop and of the monogon are even. -/
theorem small_even (o : List (Fin 2)) :
    Even (parityValue loopLayers [] o) ∧ Even (parityValue monogonLayers [] o) := by
  rw [parityValue_apply, parityValue_apply]
  constructor
  · by_cases ho : o = []
    · subst ho; decide
    · simp [loopLayers, shapeLayer, Piece.shape, StateSum.evalLayers, Shape.value,
        StateSum.coeffOf, Ne.symm ho]
  · by_cases h₀ : o = [0]
    · subst h₀; decide
    · by_cases h₁ : o = [1]
      · subst h₁; decide
      · simp [monogonLayers, shapeLayer, Piece.shape, StateSum.evalLayers, Shape.value,
          Shape.value.allLists, StateSum.coeffOf, Ne.symm h₀, Ne.symm h₁]

/-- A web with at most one vertex and an odd state sum is non-elliptic. -/
theorem isNonElliptic_of_small {t : List singleSignature.Colour} (d₀ : singleSignature.Web [] t)
    (hv : vertexCount d₀.1 ≤ 1) {o : List (Fin 2)} (ho : Odd (parityValue d₀.1 [] o)) :
    IsNonElliptic (Quot.mk _ d₀) := by
  intro d hd
  have hi : Isotopic d d₀ := Quot.eqvGen_exact hd
  rw [← hi.parityValue_eq legs_length (σ := []) rfl] at ho
  rw [← hi.vertexCount_eq] at hv
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun m h => ?_⟩
  · refine not_contains_of_even legs_length (σ := []) rfl ho (fun τ o' hτ => ?_) h
    obtain rfl : τ = [] := List.length_eq_zero_iff.1 (by simpa using hτ)
    exact (small_even o').1
  · refine not_contains_of_even legs_length (σ := []) rfl ho (fun τ o' hτ => ?_) h
    obtain rfl : τ = [] := List.length_eq_zero_iff.1 (by simpa using hτ)
    exact (small_even o').2
  · have h' : vertexCount bigonLayers ≤ vertexCount d.1 := h.vertexCount_le
    have e : vertexCount bigonLayers = 2 := by decide
    omega
  · have h' : vertexCount (polygonLayers (m.1 + 1)) ≤ vertexCount d.1 := h.vertexCount_le
    have := vertex_numbers.1 m
    omega

/-- The empty web is non-elliptic. -/
theorem empty_isNonElliptic : IsNonElliptic (Quot.mk _ (⟨[], rfl⟩ : singleSignature.Web [] [])) :=
  isNonElliptic_of_small _ (by simp [vertexCount]) (o := []) (by rw [parityValue_apply]; decide)

/-- A single vertex is non-elliptic. -/
theorem vertex_isNonElliptic :
    IsNonElliptic (Quot.mk _ (⟨[between 0 (.vertex ()) 0], by repeat' constructor⟩ :
      singleSignature.Web [] (strands 3))) :=
  isNonElliptic_of_small _ (by decide) (o := [0, 0, 0]) (by rw [parityValue_apply]; decide)

/-- A web contains itself. -/
theorem contains_self {s t : List singleSignature.Colour} (d : singleSignature.Web s t) :
    Contains d d := by
  refine ⟨[], [], [], [], d, ?_, ?_, ?_, Relation.EqvGen.refl d⟩
  · simp [isDiag_nil_iff]
  · simp [isDiag_nil_iff]
  · simp [whiskLayers]

/-- The loop and the faces with one to five sides are elliptic. -/
theorem not_isNonElliptic (m : Fin 3) :
    ¬ IsNonElliptic (Quot.mk _ (⟨_, loopLayers_isWeb⟩ : singleSignature.Web [] [])) ∧
      ¬ IsNonElliptic (Quot.mk _ (⟨_, monogonLayers_isWeb⟩ : singleSignature.Web [] (strands 1))) ∧
      ¬ IsNonElliptic (Quot.mk _
        (⟨_, bigonLayers_isWeb⟩ : singleSignature.Web (strands 1) (strands 1))) ∧
      ¬ IsNonElliptic (Quot.mk _
        (⟨_, polygonLayers_isWeb m⟩ : singleSignature.Web [] (strands (m.1 + 3)))) :=
  ⟨fun h => (h _ rfl).1 (contains_self _), fun h => (h _ rfl).2.1 (contains_self _),
    fun h => (h _ rfl).2.2.1 (contains_self _), fun h => (h _ rfl).2.2.2 m (contains_self _)⟩

/-- The hexagon as a web with six legs. -/
def hexagon : singleSignature.Web [] (strands 6) :=
  ⟨polygonLayers 4, by repeat' constructor⟩

/-- The hexagon is non-elliptic, so fewer than six sides is the exact bound. -/
theorem hexagon_isNonElliptic : IsNonElliptic (Quot.mk _ hexagon) :=
  Hexagon.hexagon_isNonElliptic

/-- Non-elliptic webs span every web space of the spider, as the source says of its basis. -/
theorem nonElliptic_span (s t : List singleSignature.Colour) :
    Submodule.span K (Set.range fun c : {c : singleSignature.WebClass s t // IsNonElliptic c} =>
      (PlanarWebCategory.ofWebClass c.1 : (⟨s⟩ : Spider v) ⟶ ⟨t⟩)) = ⊤ :=
  span_nonElliptic_eq_top v s t

/-- A loop between two strands is elliptic. -/
theorem loop_between_elliptic :
    ¬ IsNonElliptic (Quot.mk _ (⟨[between 1 (.cup ()) 1, between 1 (.cap ()) 1],
      by repeat' constructor⟩ : singleSignature.Web (strands 2) (strands 2))) := fun h =>
  (h _ rfl).1 ⟨strands 1, strands 1, [], [], _, by repeat' constructor, by repeat' constructor,
    rfl, Relation.EqvGen.refl _⟩

/-- A bigon above a vertex is elliptic. -/
theorem bigon_above_vertex_elliptic :
    ¬ IsNonElliptic (Quot.mk _ (⟨between 0 (.vertex ()) 0 :: whiskLayers [] (strands 2) bigonLayers,
      by repeat' constructor⟩ : singleSignature.Web [] (strands 3))) := fun h =>
  (h _ rfl).2.2.1 ⟨[], strands 2, [between 0 (.vertex ()) 0], [], _, by repeat' constructor,
    by repeat' constructor, rfl, Relation.EqvGen.refl _⟩

/-- The evaluation that sends every layer to `1`. -/
noncomputable def total (R : Type) [CommRing R] : signature.Diagram R →ₐ[R] R :=
  FreeAlgebra.lift R fun _ => 1

/-- A product of layers evaluates to `1`. -/
theorem total_layerProd {R : Type} [CommRing R] (d : List signature.Layer) :
    total R (layerProd R d) = 1 := by
  simp [total, layerProd, map_list_prod, List.map_map, Function.comp_def]

/-- An embedded product of layers evaluates to `1`. -/
theorem total_embedSingle {R : Type} [CommRing R] (d : List singleSignature.Layer) :
    total R (embedSingle (layerProd R d)) = 1 := by
  simp [total, embedSingle, layer, layerProd, map_list_prod, List.map_map, Function.comp_def]

/-- The value of a loop of a double strand is imposed. -/
theorem doubleLoop_mem :
    layerProd K doubleLoopLayers - (power v 18 + power v 12 + power v 10 + power v 8 + power v 6 +
      power v 2 + 2 + power v (-2) + power v (-6) + power v (-8) + power v (-10) + power v (-12) +
      power v (-18)) • 1 ∈ relations v [] [] :=
  Relation.doubleLoop

/-- At `q = 1` the relations without ends say that a loop is `7` or that a loop of a double strand
is `14`, the dimensions of the two fundamental representations of `g₂`. -/
theorem loops_one {m : signature.Diagram ℤ} (hm : m ∈ relations (1 : ℤˣ) [] []) :
    total ℤ m = 1 - 7 ∨ total ℤ m = 1 - 14 := by
  suffices key : ∀ {S T : List signature.Colour}, Relation (1 : ℤˣ) S T m → S = [] → T = [] →
      total ℤ m = 1 - 7 ∨ total ℤ m = 1 - 14 from key hm rfl rfl
  intro S T h hS hT
  cases h
  case loop =>
    exact .inl (by simp [total, embedSingle, layer, layerProd, loopLayers, power, Algebra.smul_def,
      map_ofNat])
  case bigon => simp at hS
  case doubleLoop => exact .inr (by simp [total_layerProd, power])
  case doubleEdge => simp at hS
  all_goals simp at hT

/-- The expansion of a double edge is imposed wherever its two denominators are units. -/
theorem doubleEdge_mem (a b : K) (ha : a * (power v 4 - 1 + power v (-4)) = 1)
    (hb : b * (power v 2 + 1 + power v (-2)) = 1) :
    layerProd K doubleEdgeLayers -
        embedSingle (1 - layerProd K rungLayers - a • layerProd K arcsLayers -
          b • layerProd K verticesLayers) ∈
      relations v (singleWord (strands 2)) (singleWord (strands 2)) :=
  Relation.doubleEdge a b ha hb

/-- At `q = 1` a double edge is the two strands less the rung, less the arcs and less a third of
the two vertices. -/
theorem doubleEdge_one {m : signature.Diagram ℚ}
    (hm : m ∈ relations (1 : ℚˣ) (singleWord (strands 2)) (singleWord (strands 2))) :
    total ℚ m = 1 - (1 - 1 - 1 - 1 / 3) := by
  suffices key : ∀ {S T : List signature.Colour}, Relation (1 : ℚˣ) S T m →
      S = singleWord (strands 2) → T = singleWord (strands 2) →
        total ℚ m = 1 - (1 - 1 - 1 - 1 / 3) from key hm rfl rfl
  intro S T h hS hT
  cases h
  case doubleEdge a b ha hb =>
    norm_num [power] at ha hb
    obtain rfl : a = 1 := by linarith
    obtain rfl : b = 1 / 3 := by linarith
    simp [doubleEdgeExpansion, total_layerProd, total_embedSingle]
  all_goals simp [List.replicate_succ] at hS hT

/-- A relation between webs with a double end gives the value of the face with one side or of the
face with two, all legs being double. -/
theorem relations_double_end {s t : List signature.Colour} {m : signature.Diagram K}
    (hm : m ∈ relations v s t) (hd : Strand.double ∈ s ++ t) :
    t = [Strand.double] ∧ m = layerProd K (faceLayers t) ∨
      t = [Strand.double, Strand.double] ∧ m = layerProd K (faceLayers t) -
        (power v 2 + 2 + power v (-2)) • layerProd K [([], .cup Strand.double, [])] := by
  have h : Relation v s t m := hm
  cases h
  all_goals first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩ | simp at hd

/-- Modulo the relations between webs with single ends, which are those of the source's list, the
faces with double legs stay open: over `ℤ/7` at a cube root of unity the one with one side is not
zero. -/
theorem doubleMonogon_ne_zero :
    (PlanarWebCategory.homMk (layerProd (ZMod 13) (faceLayers [Strand.double]))
      (prod_mem_cells (faceLayers_isWeb _)) :
        (⟨[]⟩ : PlanarWebCategory signature fun s t =>
          {m ∈ relations FurtherTheory.G2Spider.rootTwelve s t | Strand.double ∉ s ++ t}) ⟶
            ⟨[Strand.double]⟩) ≠ 0 :=
  FurtherTheory.G2Spider.doubleMonogon_ne_zero

/-- The second of them does not follow from the first and the source's list either: there a face
with two sides and two double legs is no multiple of a double strand. -/
theorem doubleBigon_ne_smul (c : ZMod 13) :
    (PlanarWebCategory.homMk (layerProd (ZMod 13) (faceLayers [Strand.double, Strand.double]))
      (prod_mem_cells (faceLayers_isWeb _)) :
        (⟨[]⟩ : PlanarWebCategory signature fun s t =>
          {m | m ∈ relations FurtherTheory.G2Spider.rootTwelve s t ∧
            t ≠ [Strand.double, Strand.double]}) ⟶ ⟨[Strand.double, Strand.double]⟩) ≠
      c • PlanarWebCategory.homMk (layerProd (ZMod 13) [([], .cup Strand.double, [])])
        (prod_mem_cells (by repeat' constructor)) :=
  FurtherTheory.G2Spider.doubleBigon_ne_smul c

/-- The double edge and the loop of a double strand are webs. -/
theorem doubleEdge_isWeb :
    signature.IsWeb (singleWord (strands 2)) (singleWord (strands 2)) doubleEdgeLayers ∧
      signature.IsWeb [] [] doubleLoopLayers := by
  constructor <;> (repeat' constructor)

/-- The three single-stranded pictures of the expansion are webs on two strands. -/
theorem expansion_isWeb :
    singleSignature.IsWeb (strands 2) (strands 2) rungLayers ∧
      singleSignature.IsWeb (strands 2) (strands 2) arcsLayers ∧
        singleSignature.IsWeb (strands 2) (strands 2) verticesLayers := by
  refine ⟨?_, ?_, ?_⟩ <;> (repeat' constructor)

/-- The expansion of a double edge is a combination of webs on two strands. -/
theorem expansion_mem (a b : K) :
    doubleEdgeExpansion a b ∈ webSpan K (S := singleSignature) (strands 2) (strands 2) :=
  sub_mem (sub_mem (sub_mem (one_mem_cells () _) (prod_mem_cells (by repeat' constructor)))
      (Submodule.smul_mem _ a (prod_mem_cells (by repeat' constructor))))
    (Submodule.smul_mem _ b (prod_mem_cells (by repeat' constructor)))

/-- Morphisms of webs are subtracted as combinations. -/
theorem homMk_sub {s t : Spider v} {m n : singleSignature.Diagram K}
    (hm : m ∈ webSpan K s.word t.word) (hn : n ∈ webSpan K s.word t.word) :
    (PlanarWebCategory.homMk (m - n) (sub_mem hm hn) : s ⟶ t) =
      PlanarWebCategory.homMk m hm - PlanarWebCategory.homMk n hn :=
  eq_sub_of_add_eq ((Hom₂.mk_add (sub_mem hm hn) hn).symm.trans
    (PlanarWebCategory.homMk_congr (sub_add_cancel m n)))

/-- In the spider the expansion of a double edge is killed by arcs and by vertices, is a multiple
of an idempotent by `q + 2 + q⁻¹`, and its closure is that multiple of the value of a loop of a
double strand, so the two relations with double edges follow from the six others. -/
theorem expansion_value {d e : Kˣ} (hd : (d : K) = power v 2 + 1 + power v (-2))
    (he : (e : K) = power v 4 - 1 + power v (-4)) :
    let E : strandsObj v 2 ⟶ strandsObj v 2 :=
      PlanarWebCategory.homMk (doubleEdgeExpansion (e⁻¹ : Kˣ).val (d⁻¹ : Kˣ).val)
        (expansion_mem _ _)
    E ≫ arcBelow v = 0 ∧ E ≫ joinHom v = 0 ∧
      E ≫ E = (power v 2 + 2 + power v (-2)) • E ∧
      closeStrands v E = ((power v 2 + 2 + power v (-2)) *
        (power v 18 + power v 12 + power v 10 + power v 8 + power v 6 + power v 2 + 2 +
          power v (-2) + power v (-6) + power v (-8) + power v (-10) + power v (-12) +
          power v (-18))) • 𝟙 _ := by
  intro E
  have hE : E = ((d * e)⁻¹ : Kˣ).val • doubleEdge v := by
    rw [doubleEdge_expansion v hd he]
    exact (homMk_sub v _ _).trans (congrArg₂ (· - ·) ((homMk_sub v _ _).trans (congrArg₂ (· - ·)
      ((homMk_sub v _ _).trans rfl)
        ((Hom₂.mk_smul _ (prod_mem_cells (by repeat' constructor))).trans
          (congrArg (_ • ·) ((PlanarWebCategory.homMk_congr rfl).trans
            (sliceHom_comp v (a := [(0, .cap ())]) (b := [(0, .cup ())]) rfl rfl).symm)))))
      ((Hom₂.mk_smul _ (prod_mem_cells (by repeat' constructor))).trans
        (congrArg (_ • ·) ((PlanarWebCategory.homMk_congr rfl).trans
          (sliceHom_comp v (a := G2Layers.join 0) (b := G2Layers.fork 0) rfl rfl).symm))))
  have hu : ((d * e)⁻¹ : Kˣ).val * (power v 2 + 1 + power v (-2)) *
      (power v 4 - 1 + power v (-4)) = 1 := by
    rw [← hd, ← he, mul_assoc, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hE]
  · rw [Linear.smul_comp, doubleEdge_cap, smul_zero]
  · rw [Linear.smul_comp, doubleEdge_join, smul_zero]
  · rw [Linear.smul_comp, Linear.comp_smul, doubleEdge_comp_doubleEdge, smul_smul, smul_smul,
      smul_smul]
    congr 1
    linear_combination ((d * e)⁻¹ : Kˣ).val * (power v 2 + 2 + power v (-2)) * hu
  · rw [map_smul, closeStrands_doubleEdge, smul_smul]
    congr 1
    linear_combination ((power v 2 + 2 + power v (-2)) *
        (power v 18 + power v 12 + power v 10 + power v 8 + power v 6 + power v 2 + 2 +
          power v (-2) + power v (-6) + power v (-8) + power v (-10) + power v (-12) +
          power v (-18))) * hu

/-- In the spider the single strands by which any relation replaces a double edge die under a cap
and under a vertex, as the source's idempotent does. -/
theorem doubleEdge_killed {m : signature.Diagram K}
    (hm : m ∈ relations v (singleWord (strands 2)) (singleWord (strands 2))) :
    ∃ hx : FreeAlgebra.lift K (singlePart (K := K)) m ∈
        webSpan K (S := singleSignature) (strands 2) (strands 2),
      let X : strandsObj v 2 ⟶ strandsObj v 2 := PlanarWebCategory.homMk _ hx
      X ≫ arcBelow v = 0 ∧ X ≫ joinHom v = 0 := by
  suffices key : ∀ {S T : List signature.Colour}, Relation v S T m →
      S = singleWord (strands 2) → T = singleWord (strands 2) →
        ∃ (a b : K), a * (power v 4 - 1 + power v (-4)) = 1 ∧
          b * (power v 2 + 1 + power v (-2)) = 1 ∧
            m = layerProd K doubleEdgeLayers - embedSingle (doubleEdgeExpansion a b) by
    obtain ⟨a, b, ha, hb, rfl⟩ := key hm rfl rfl
    let d : Kˣ := ⟨power v 2 + 1 + power v (-2), b, by rw [mul_comm]; exact hb, hb⟩
    let e : Kˣ := ⟨power v 4 - 1 + power v (-4), a, by rw [mul_comm]; exact ha, ha⟩
    have hd : FreeAlgebra.lift K (singlePart (K := K)) (layerProd K doubleEdgeLayers) = 0 := by
      simp [doubleEdgeLayers, layerProd, singlePart]
    have hv : FreeAlgebra.lift K (singlePart (K := K))
        (layerProd K doubleEdgeLayers - embedSingle (doubleEdgeExpansion a b)) =
          -doubleEdgeExpansion a b := by
      rw [map_sub, lift_singlePart_embedSingle, hd, zero_sub]
    obtain ⟨h₁, h₂, -, -⟩ := expansion_value v (d := d) (e := e) rfl rfl
    refine ⟨hv ▸ neg_mem (expansion_mem a b), ?_⟩
    have hX : ∀ hx, (PlanarWebCategory.homMk _ hx : strandsObj v 2 ⟶ strandsObj v 2) =
        -PlanarWebCategory.homMk (doubleEdgeExpansion a b) (expansion_mem a b) := fun hx => by
      refine (PlanarWebCategory.homMk_congr (hn := sub_mem (zero_mem _) (expansion_mem a b))
        (hv.trans (zero_sub _).symm)).trans ?_
      rw [homMk_sub v (zero_mem _) (expansion_mem a b)]
      exact (congrArg (· - _) Hom₂.mk_zero).trans (zero_sub _)
    simp only [hX]
    exact ⟨(Preadditive.neg_comp _ _).trans ((congrArg Neg.neg h₁).trans neg_zero),
      (Preadditive.neg_comp _ _).trans ((congrArg Neg.neg h₂).trans neg_zero)⟩
  intro S T h hS hT
  cases h
  case doubleEdge a b ha hb => exact ⟨a, b, ha, hb, rfl⟩
  all_goals simp [List.replicate_succ] at hS hT

/-- In the three-dimensional model the single part of a relation on a double edge is minus the
expansion at `1` and `-1`. -/
theorem singlePart_doubleEdge_model {m : signature.Diagram (ZMod 13)}
    (hm : m ∈ relations rootNegOne (singleWord (strands 2)) (singleWord (strands 2))) :
    FreeAlgebra.lift (ZMod 13) (singlePart (K := ZMod 13)) m = -doubleEdgeExpansion 1 (-1) := by
  suffices key : ∀ {S T : List signature.Colour}, Relation rootNegOne S T m →
      S = singleWord (strands 2) → T = singleWord (strands 2) →
        FreeAlgebra.lift (ZMod 13) (singlePart (K := ZMod 13)) m =
          -doubleEdgeExpansion 1 (-1) from key hm rfl rfl
  intro S T h hS hT
  cases h
  case doubleEdge a b ha hb =>
    obtain rfl : a = 1 := by clear hb hm; revert a; decide
    obtain rfl : b = -1 := by clear ha hm; revert b; decide
    rw [map_sub, lift_singlePart_embedSingle,
      show FreeAlgebra.lift (ZMod 13) (singlePart (K := ZMod 13))
        (layerProd (ZMod 13) doubleEdgeLayers) = 0 by
          simp [doubleEdgeLayers, layerProd, singlePart], zero_sub]
  all_goals simp [List.replicate_succ] at hS hT

/-- In the three-dimensional model of the other relations the single strands that replace a
double edge die under a cap. -/
theorem doubleEdge_cap_model {m : signature.Diagram (ZMod 13)}
    (hm : m ∈ relations rootNegOne (singleWord (strands 2)) (singleWord (strands 2))) :
    stateOp threeModel.loc (FreeAlgebra.lift (ZMod 13) (singlePart (K := ZMod 13)) m *
      layerProd (ZMod 13) [between 0 (.cap ()) 0]) (Finsupp.single [1, 1] 1) = 0 := by
  rw [singlePart_doubleEdge_model hm]
  refine StateSum.stateOp_eq_zero_of_evalTerms threeValue
    [(-1, [between 0 (.cap ()) 0]), (1, rungLayers ++ [between 0 (.cap ()) 0]),
      (1, arcsLayers ++ [between 0 (.cap ()) 0]),
      (-1, verticesLayers ++ [between 0 (.cap ()) 0])] [1, 1] ?_ ?_
  · simp only [doubleEdgeExpansion, layerProd, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.map_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      add_zero, one_smul, neg_smul, neg_mul, sub_mul, one_mul, neg_sub]
    abel
  · decide +kernel

/-- In the same model they die under a vertex that joins the two strands. -/
theorem doubleEdge_vertex_model {m : signature.Diagram (ZMod 13)}
    (hm : m ∈ relations rootNegOne (singleWord (strands 2)) (singleWord (strands 2))) :
    stateOp threeModel.loc (FreeAlgebra.lift (ZMod 13) (singlePart (K := ZMod 13)) m *
      layerProd (ZMod 13) [between 0 (.vertex ()) 2, between 2 (.cap ()) 1, between 1 (.cap ()) 0])
        (Finsupp.single [0, 1] 1) = 0 := by
  rw [singlePart_doubleEdge_model hm]
  refine StateSum.stateOp_eq_zero_of_evalTerms threeValue
    [(-1, [between 0 (.vertex ()) 2, between 2 (.cap ()) 1, between 1 (.cap ()) 0]),
      (1, rungLayers ++ [between 0 (.vertex ()) 2, between 2 (.cap ()) 1, between 1 (.cap ()) 0]),
      (1, arcsLayers ++ [between 0 (.vertex ()) 2, between 2 (.cap ()) 1, between 1 (.cap ()) 0]),
      (-1, verticesLayers ++
        [between 0 (.vertex ()) 2, between 2 (.cap ()) 1, between 1 (.cap ()) 0])] [0, 1] ?_ ?_
  · simp only [doubleEdgeExpansion, layerProd, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.map_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      add_zero, one_smul, neg_smul, neg_mul, sub_mul, one_mul, neg_sub]
    abel
  · decide +kernel

/-- No signature is both of the two, so it is no choice which webs `Skein.G2.IsNonElliptic` and
`Skein.G2.Spider` are about. -/
theorem strandTypes_subsingleton (S : PlanarWebSignature) :
    Subsingleton ((S = singleSignature) ⊕' (S = signature)) := by
  have h : singleSignature ≠ signature := fun h => by
    simpa using congrArg (fun S : PlanarWebSignature => Nat.card S.Colour) h
  refine ⟨fun a b => ?_⟩
  rcases a with a | a <;> rcases b with b | b
  · rfl
  · exact absurd (a.symm.trans b) h
  · exact absurd (b.symm.trans a) h
  · rfl

open BoundaryWebs in
/-- On webs of single strands the bound of six sides is the source's condition on formal angles:
such a web is non-elliptic exactly when it is so among the webs on both kinds of strands. -/
theorem isNonElliptic_single {s t : List singleSignature.Colour}
    (c : singleSignature.WebClass s t) : IsNonElliptic c ↔ IsNonElliptic (embedMap.webClass c) :=
  FurtherTheory.G2Spider.isNonElliptic_single_iff c

open BoundaryWebs in
/-- The condition does not depend on how the faces are drawn: it is also that of
`Skein.G2.BoundaryWebs.IsNonEllipticWeb`, where the first and last corner are joined first and
angles count in sixths of a turn. -/
theorem isNonElliptic_drawing {s t : List signature.Colour} (c : signature.WebClass s t) :
    IsNonElliptic c ↔ IsNonEllipticWeb c :=
  FurtherTheory.G2Spider.isNonElliptic_iff_isNonEllipticWeb c

/-- A web on both kinds of strands contains itself. -/
theorem contains_refl {s t : List signature.Colour} (d : signature.Web s t) : Contains d d :=
  FurtherTheory.G2Spider.contains_of_slices (.refl _ _)

/-- A face with a total exterior angle of at most a full turn is non-elliptic exactly when it is
flat. -/
theorem face_isNonElliptic_iff {w : List Strand}
    (hw : (w.map fun c => 180 - formalAngle c).sum ≤ 360) :
    IsNonElliptic (Quot.mk _ (⟨_, faceLayers_isWeb w⟩ : signature.Web [] w)) ↔
      (w.map fun c => 180 - formalAngle c).sum = 360 := by
  refine ⟨fun h => hw.antisymm (not_lt.1 fun hlt => ?_),
    FurtherTheory.G2Spider.isNonElliptic_face⟩
  exact (h _ rfl).2.2 w hlt (contains_refl _)

/-- The source's example: the pentagon with single legs is elliptic, and the one with a double leg
is flat, so it is not. -/
theorem pentagons :
    ¬ IsNonElliptic (Quot.mk _ (⟨_, faceLayers_isWeb [Strand.single, Strand.single, Strand.single,
      Strand.single, Strand.single]⟩ : signature.Web [] _)) ∧
    IsNonElliptic (Quot.mk _ (⟨_, faceLayers_isWeb [Strand.single, Strand.single, Strand.double,
      Strand.single, Strand.single]⟩ : signature.Web [] _)) := by
  rw [face_isNonElliptic_iff (by decide), face_isNonElliptic_iff (by decide)]
  decide

/-- A face of more than a full turn is non-elliptic too: the hexagon with six double legs. -/
theorem doubleHexagon_isNonElliptic :
    IsNonElliptic (Quot.mk _
      (⟨_, faceLayers_isWeb (List.replicate 6 Strand.double)⟩ : signature.Web [] _)) :=
  FurtherTheory.G2Spider.isNonElliptic_of_directions _
    [(0, true), (2, true), (4, true), (0, true), (2, true), (4, true)] (by decide +kernel)

/-- Double strands may end at the boundary: a double strand and a vertex with a double leg are
non-elliptic. -/
theorem double_ends_isNonElliptic :
    IsNonElliptic (Quot.mk _ (⟨[([], .cup Strand.double, [])], by repeat' constructor⟩ :
      signature.Web [] [Strand.double, Strand.double])) ∧
    IsNonElliptic (Quot.mk _ (⟨[([], .vertex (some 0), [])], by repeat' constructor⟩ :
      signature.Web [] [Strand.single, Strand.single, Strand.double])) :=
  ⟨FurtherTheory.G2Spider.isNonElliptic_of_directions _ [(0, false), (3, true)] (by decide +kernel),
    FurtherTheory.G2Spider.isNonElliptic_of_directions _ [(0, false), (1, false), (3, true)]
      (by decide +kernel)⟩

/-- Non-elliptic webs with ends of both kinds span all webs with these ends modulo the relations and
the values of the two smallest faces with double legs, where `q² - 1 + q⁻²`, `q + 1 + q⁻¹` and
`q + 2 + q⁻¹` are units. -/
theorem nonElliptic_span_both {a b k : K} (ha : a * (power v 4 - 1 + power v (-4)) = 1)
    (hb : b * (power v 2 + 1 + power v (-2)) = 1) (hk : k * (power v 2 + 2 + power v (-2)) = 1)
    (s t : List signature.Colour) :
    Submodule.span K (Set.range fun c : {c : signature.WebClass s t // IsNonElliptic c} =>
      (PlanarWebCategory.ofWebClass c.1 : (⟨s⟩ : G2.Spider v) ⟶ ⟨t⟩)) = ⊤ :=
  FurtherNotions.G2Spider.span_nonElliptic_eq_top ⟨ha, hb, hk⟩ s t

/-- A double edge between two vertices and a loop of a double strand do not occur in a non-elliptic
web. -/
theorem double_inside_elliptic :
    ¬ IsNonElliptic (Quot.mk _ (⟨_, doubleEdgeLayers_isWeb⟩ :
      signature.Web (singleWord (strands 2)) (singleWord (strands 2)))) ∧
    ¬ IsNonElliptic (Quot.mk _ (⟨_, doubleLoopLayers_isWeb⟩ : signature.Web [] [])) :=
  ⟨fun h => (h _ rfl).1 (contains_refl _), fun h => (h _ rfl).2.1 (contains_refl _)⟩

section SingleEnds

open BoundaryWebs

/-- Isotopy does not depend on how the ends are written. -/
theorem isotopic_of_eq {a b a' b' : List singleSignature.Colour} (ha : a = a') (hb : b = b')
    {x y : singleSignature.Web a b} {x' y' : singleSignature.Web a' b'} (hx : x.1 = x'.1)
    (hy : y.1 = y'.1) (h : Isotopic x y) : Isotopic x' y' := by
  subst ha hb
  obtain rfl := Subtype.ext hx
  obtain rfl := Subtype.ext hy
  exact h

/-- Webs of single strands that are isotopic among all webs are isotopic. -/
theorem embed_webClass_injective {s t : List singleSignature.Colour} :
    Function.Injective (embedMap.webClass (s := s) (t := t)) := by
  intro a b h
  obtain ⟨x, rfl⟩ := Quot.exists_rep a
  obtain ⟨y, rfl⟩ := Quot.exists_rep b
  exact Quot.eqvGen_sound (isotopic_of_eq (word_forget_embed s) (word_forget_embed t)
    (layers_forget_embed x.1) (layers_forget_embed y.1)
    (forgetMap.isotopic (Quot.eqvGen_exact h)))

/-- A word without double strands is a word of single strands. -/
theorem word_embed_forget {w : List Strand} (h : Strand.double ∉ w) :
    embedMap.word (forgetMap.word w) = w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [List.mem_cons, not_or] at h
    cases c
    · exact congrArg (Strand.single :: ·) (ih h.2)
    · exact absurd rfl h.1

/-- A layer without double strands is the image of a layer of single strands. -/
theorem layers_embed_forget {d : List signature.Layer}
    (h : ∀ x ∈ d, Strand.double ∉ x.1 ++ x.2.1.dom ++ x.2.1.cod ++ x.2.2) :
    embedMap.layers (forgetMap.layers d) = d := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    obtain ⟨l, p, r⟩ := x
    have hx := h (l, p, r) (List.mem_cons_self ..)
    simp only [List.mem_append, not_or] at hx
    have e : embedMap.piece (forgetMap.piece p) = p := by
      rcases p with c | c | (_ | i)
      · cases c
        · rfl
        · simp [Piece.cod] at hx
      · cases c
        · rfl
        · simp [Piece.dom] at hx
      · rfl
      · have hi : Strand.double ∈ signature.legs (some i) := by
          clear hx h
          revert i
          decide
        exact absurd hi hx.1.2
    exact congrArg₂ List.cons
      (Prod.ext (word_embed_forget hx.1.1.1) (Prod.ext e (word_embed_forget hx.2)))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A web on both kinds of strands in which no double strand occurs is non-elliptic for the formal
angles exactly when it is the image of a non-elliptic web of single strands, and then of one
only: the predicate is the whole of that condition on such webs. -/
theorem nonElliptic_single_exact {s t : List singleSignature.Colour}
    (d : signature.Web (singleWord s) (singleWord t))
    (h : ∀ x ∈ d.1, Strand.double ∉ x.1 ++ x.2.1.dom ++ x.2.1.cod ++ x.2.2) :
    IsNonElliptic (Quot.mk _ d) ↔
      ∃! c : singleSignature.WebClass s t,
        IsNonElliptic c ∧ embedMap.webClass c = Quot.mk _ d := by
  have hw : singleSignature.IsWeb s t (forgetMap.layers d.1) := by
    have h₀ : singleSignature.IsWeb (forgetMap.word (embedMap.word s))
        (forgetMap.word (embedMap.word t)) (forgetMap.layers d.1) := forgetMap.isWeb d.2
    rwa [word_forget_embed, word_forget_embed] at h₀
  have e : embedMap.webClass (Quot.mk _ (⟨_, hw⟩ : singleSignature.Web s t)) = Quot.mk _ d :=
    congrArg (Quot.mk _) (Subtype.ext (layers_embed_forget h))
  refine ⟨fun hd => ⟨Quot.mk _ (⟨_, hw⟩ : singleSignature.Web s t),
    ⟨(isNonElliptic_single _).2 (by rwa [e]), e⟩,
    fun c hc => embed_webClass_injective (hc.2.trans e.symm)⟩, ?_⟩
  rintro ⟨c, ⟨hc, he⟩, -⟩
  rw [← he]
  exact (isNonElliptic_single c).1 hc

/-- Kuperberg's numbers of basis webs: with `k = 0, …, 6` ends there are `1, 0, 1, 1, 4, 10, 35`
non-elliptic webs, the dimensions of the invariants of the powers of the seven-dimensional
module, so no basis web with single ends is missing. -/
theorem nonElliptic_counts :
    (List.range 7).map (fun k =>
      Nat.card {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c}) =
        [1, 0, 1, 1, 4, 10, 35] :=
  SignatureSanity.card_nonElliptic_values

/-- The number of non-elliptic webs with `k` ends, for `k` up to six. -/
theorem nonElliptic_card {k : ℕ} (hk : k < 7) :
    Nat.card {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c} =
      [1, 0, 1, 1, 4, 10, 35][k]'(by simpa using hk) := by
  have e := congrArg (fun l : List ℕ => l.getD k 0) nonElliptic_counts
  interval_cases k <;> exact e

/-- A closed web is non-elliptic only when it is empty. -/
theorem closed_isNonElliptic_iff (c : singleSignature.WebClass [] []) :
    IsNonElliptic c ↔ c = Quot.mk _ (⟨[], rfl⟩ : singleSignature.Web [] []) := by
  refine ⟨fun h => ?_, fun h => h ▸ empty_isNonElliptic⟩
  obtain ⟨h₁, -⟩ := Nat.card_eq_one_iff_unique.1 (nonElliptic_card (k := 0) (by decide))
  exact congrArg Subtype.val (@Subsingleton.elim _ h₁ ⟨c, h⟩ ⟨_, empty_isNonElliptic⟩)

/-- No web with a single end is non-elliptic. -/
theorem one_end_elliptic (c : singleSignature.WebClass [] (strands 1)) : ¬ IsNonElliptic c := by
  intro h
  have := finite_nonElliptic 1
  rcases Nat.card_eq_zero.1 (nonElliptic_card (k := 1) (by decide)) with h₀ | h₀
  · exact h₀.elim ⟨c, h⟩
  · exact not_finite {c : singleSignature.WebClass [] (strands 1) // IsNonElliptic c}

/-- An arc is non-elliptic. -/
theorem arc_isNonElliptic :
    IsNonElliptic (Quot.mk _
      (⟨[between 0 (.cup ()) 0], by repeat' constructor⟩ : singleSignature.Web [] (strands 2))) :=
  isNonElliptic_of_small _ (by decide) (o := [0, 0]) (by rw [parityValue_apply]; decide)

/-- A web with two ends and a vertex is elliptic, so a bigon with both legs upwards is. -/
theorem two_ends_vertex_elliptic (d : singleSignature.Web [] (strands 2))
    (hd : 0 < vertexCount d.1) : ¬ IsNonElliptic (Quot.mk _ d) := by
  intro h
  obtain ⟨h₁, -⟩ := Nat.card_eq_one_iff_unique.1 (nonElliptic_card (k := 2) (by decide))
  have e := congrArg Subtype.val (@Subsingleton.elim _ h₁ ⟨_, h⟩ ⟨_, arc_isNonElliptic⟩)
  have := Isotopic.vertexCount_eq (Quot.eqvGen_exact e)
  rw [this] at hd
  exact absurd hd (by decide)

/-- The bigon with both legs upwards is elliptic. -/
theorem bigon_up_elliptic (h : singleSignature.IsWeb [] (strands 2) (polygonLayers 0)) :
    ¬ IsNonElliptic (Quot.mk _ (⟨_, h⟩ : singleSignature.Web [] (strands 2))) :=
  two_ends_vertex_elliptic _ (show 0 < vertexCount (polygonLayers 0) by decide)

/-- A cup is a web. -/
theorem cup_mem : layerProd K [between 0 (.cup ()) 0] ∈ webSpan K [] (strands 2) :=
  prod_mem_cells (by repeat' constructor)

/-- Every combination of webs of single strands with two ends upwards is a multiple of an arc. -/
theorem exists_smul_cup (g : (⟨[]⟩ : Spider v) ⟶ ⟨strands 2⟩) :
    ∃ r : K, g = r • PlanarWebCategory.homMk (layerProd K [between 0 (.cup ()) 0]) cup_mem := by
  obtain ⟨h₁, -⟩ := Nat.card_eq_one_iff_unique.1 (nonElliptic_card (k := 2) (by decide))
  have key : g ∈ Submodule.span K ({PlanarWebCategory.homMk (layerProd K [between 0 (.cup ()) 0])
      cup_mem} : Set ((⟨[]⟩ : Spider v) ⟶ ⟨strands 2⟩)) := by
    refine Submodule.span_le.2 ?_ ((span_nonElliptic_eq_top v [] (strands 2)).ge
      (Submodule.mem_top (x := g)))
    rintro _ ⟨c, rfl⟩
    obtain rfl : c = ⟨_, arc_isNonElliptic⟩ := h₁.elim _ _
    exact Submodule.subset_span rfl
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 key
  exact ⟨r, hr.symm⟩

open FurtherTheory.G2Spider FurtherNotions.G2Spider in
/-- Nothing goes to a single double end: where `q² - 1 + q⁻²`, `q + 1 + q⁻¹` and `q + 2 + q⁻¹` are
units and the two smallest faces with double legs have their values, every combination of webs whose
only end is a double strand is zero, as the fourteen-dimensional module has no invariants. -/
theorem double_end_eq_zero {a b c : K} (ha : a * (power v 4 - 1 + power v (-4)) = 1)
    (hb : b * (power v 2 + 1 + power v (-2)) = 1) (hc : c * (power v 2 + 2 + power v (-2)) = 1)
    (f : (⟨[]⟩ : G2.Spider v) ⟶ ⟨[Strand.double]⟩) : f = 0 := by
  have h : Inverses v a b c := ⟨ha, hb, hc⟩
  have := inclusion_full v ha hb
  let s : (spiderInclusion v).obj (strandsObj v 0) ⟶ (spiderInclusion v).obj (strandsObj v 2) :=
    f ≫ (toSpider v).map (splitDouble v)
  obtain ⟨g, hg⟩ := (spiderInclusion v).map_surjective s
  obtain ⟨r, hr⟩ := exists_smul_cup v g
  have e : s ≫ spiderJoin v = 0 := by
    rw [← hg, hr, Functor.map_smul, Linear.smul_comp]
    exact (congrArg (r • ·) (comp_joinDouble_eq_zero h (cup_doubleEdge v))).trans (smul_zero r)
  have e₁ : s ≫ spiderJoin v = (power v 2 + 2 + power v (-2)) • f :=
    (Category.assoc f _ (spiderJoin v)).trans
      ((congrArg (f ≫ ·) (splitDouble_comp_joinDouble v)).trans
        ((Linear.comp_smul _ _ _ f _ (𝟙 _)).trans (congrArg (_ • ·) (Category.comp_id f))))
  exact ((one_smul K f).symm.trans (congrArg (· • f) hc.symm)).trans ((mul_smul _ _ f).trans
    ((congrArg (c • ·) (e₁.symm.trans e)).trans
      (smul_zero (A := (⟨[]⟩ : G2.Spider v) ⟶ ⟨[Strand.double]⟩) c)))

end SingleEnds

end Skein.G2.Sanity
