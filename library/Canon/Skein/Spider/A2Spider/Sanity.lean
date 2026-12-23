/-
Checks of the presentation of the A2 spider.
-/
import Canon.Skein.Spider.A2Spider
import Canon.Lemmas.WebCategory.DiagEq
import Canon.Lemmas.WebCategory.Invariants
import Canon.Lemmas.Skein.Spider.A2.ClassicalModel
import Canon.Lemmas.WebCategory.FullFaithful
import Canon.Lemmas.Skein.Spider.A2.Invariant

/-!
# The A2 spider: relations, values and a model

The three relations give the values of loop, bigon and square in the spider; at `q = 1` over `ℤ`
they hold for the invariant tensors of `sl₃`, so the spider is not zero.  A strand is dual to the
reversed one, a rotated vertex is the vertex, and a word whose signs do not add up to a multiple of
three has no webs out of the empty word.  Over every field and at every parameter the quantum
state sums show that scalars of straight strands are faithful, so loop and bigon have only the
source's values, and that the two pairings in the value of a square are independent.  The web space
of `+++---` has dimension six, as in the source.
-/

namespace Skein.A2.Sanity

open CategoryTheory PresentedBicategory

open PlanarWebSignature QuantumGroup

variable {K : Type} [CommRing K] (v : Kˣ)

/-- A member of a set of relations vanishes in the category that it presents. -/
theorem homMk_eq_of_mem {rel : signature.Relations K} {s t : PlanarWebCategory signature rel}
    {m n : signature.Diagram K} {hm : m ∈ webSpan K s.word t.word}
    {hn : n ∈ webSpan K s.word t.word} (h : m - n ∈ rel s.word t.word) :
    (PlanarWebCategory.homMk m hm : s ⟶ t) = PlanarWebCategory.homMk n hn :=
  Hom₂.mk_eq_mk_iff.2 (mem_ideal_of_mem (R := PlanarWebCategory.allRelations rel)
    (Or.inr h) (sub_mem hm hn))

/-- A relation between two words is a zero morphism between these objects of the spider. -/
theorem relation_vanishes {s t : Spider v} {m : signature.Diagram K}
    {hm : m ∈ webSpan K s.word t.word} (h : Relation v s.word t.word m) :
    (PlanarWebCategory.homMk m hm : s ⟶ t) = 0 :=
  (homMk_eq_of_mem (rel := relations v) (n := 0) (hn := zero_mem _)
    (by rw [sub_zero]; exact h)).trans Hom₂.mk_zero

/-- Only the bigon relates two single strands, and it keeps the sign. -/
theorem relation_strand {e e' : ℤˣ} {m : signature.Diagram K} (h : Relation v [e] [e'] m) :
    e' = e ∧ m = layerProd K (bigonLayers e) + qInt v 2 • 1 := by
  cases h with
  | bigon e => exact ⟨rfl, rfl⟩

/-- A scalar multiple of straight strands. -/
theorem smul_id (c : K) (l : List signature.Colour) :
    c • 𝟙 (⟨l⟩ : Spider v) =
      PlanarWebCategory.homMk (c • 1) (Submodule.smul_mem _ c (one_mem_cells () l)) :=
  (Hom₂.mk_smul c (one_mem_cells () l)).symm

/-- A loop of either orientation is `[3]`. -/
theorem loop_value (e : ℤˣ) :
    (PlanarWebCategory.cup (relations v) e ≫ PlanarWebCategory.cap (relations v) e :
        (⟨[]⟩ : Spider v) ⟶ ⟨[]⟩) = qInt v 3 • 𝟙 (⟨[]⟩ : Spider v) := by
  rw [smul_id]
  refine (Hom₂.comp_mk _ _).trans ?_
  refine homMk_eq_of_mem (s := ⟨[]⟩) (t := ⟨[]⟩) ?_
  simpa [relations, loopLayers, layerProd, layer] using Relation.loop (v := v) e

/-- In the spider a loop of either orientation is `q + 1 + q⁻¹` times the empty web, in the
source's `q = v ^ 2`. -/
theorem loop_web_value (e : ℤˣ) :
    (PlanarWebCategory.homMk (layerProd K (loopLayers e)) (prod_mem_cells (loopLayers_isWeb e)) :
        (⟨[]⟩ : Spider v) ⟶ ⟨[]⟩) =
      (((v ^ (2 : ℤ) : Kˣ) : K) + 1 + ((v ^ (-2 : ℤ) : Kˣ) : K)) • 𝟙 (⟨[]⟩ : Spider v) := by
  rw [smul_id]
  refine homMk_eq_of_mem (s := ⟨[]⟩) (t := ⟨[]⟩) ?_
  have h : qInt v 3 = ((v ^ (2 : ℤ) : Kˣ) : K) + 1 + ((v ^ (-2 : ℤ) : Kˣ) : K) := by
    simp [qInt, Finset.sum_range_succ, show (3 : ℤ).sign = 1 from rfl]
  rw [← h]
  exact Relation.loop (v := v) e

/-- A bigon is `-[2]` times its strand. -/
theorem bigon_value (e : ℤˣ) :
    (PlanarWebCategory.homMk (layerProd K (bigonLayers e))
        (prod_mem_cells (bigonLayers_isWeb e)) : (⟨[e]⟩ : Spider v) ⟶ ⟨[e]⟩) =
      (-qInt v 2) • 𝟙 (⟨[e]⟩ : Spider v) := by
  rw [smul_id]
  refine homMk_eq_of_mem ?_
  simpa [relations] using Relation.bigon (v := v) e

/-- The value of a loop of either orientation is `[3]`. -/
theorem hasValue_loop (e : ℤˣ) : Spider.HasValue v (loop e) (qInt v 3) := by
  rw [Spider.HasValue, smul_id]
  exact homMk_eq_of_mem (Relation.loop e)

/-- The value of a bigon of either orientation is `-[2]`. -/
theorem hasValue_bigon (e : ℤˣ) : Spider.HasValue v (bigon e) (-qInt v 2) :=
  bigon_value v e

/-- The loop relation is imposed with the value `[3]`. -/
theorem loop_mem (e : ℤˣ) :
    layerProd K (loopLayers e) - qInt v 3 • 1 ∈ relations v [] [] :=
  Relation.loop e

/-- The bigon relation is imposed with the value `-[2]`. -/
theorem bigon_mem (e : ℤˣ) :
    layerProd K (bigonLayers e) + qInt v 2 • 1 ∈ relations v [e] [e] :=
  Relation.bigon e

/-- The square relation is imposed with the two planar pairings, both with coefficient one. -/
theorem square_mem (e : ℤˣ) :
    layerProd K (squareLayers e) -
        layerProd K [([], .cup e, []), ([e, -e], .cup e, [])] -
        layerProd K [([], .cup e, []), ([e], .cup (-e), [-e])] ∈
      relations v [] [e, -e, e, -e] := by
  simpa [relations, layerProd, layer] using Relation.square (v := v) e

/-- Nothing else is imposed on the empty word: the only relations there are the loops. -/
theorem relations_nil {m : signature.Diagram K} (h : m ∈ relations v [] []) :
    ∃ e, m = layerProd K (loopLayers e) - qInt v 3 • 1 := by
  cases h with
  | loop e => exact ⟨e, rfl⟩

/-- The quantum integers used by the relations at `q = 1`. -/
theorem qInt_one_two_three : qInt (1 : ℤˣ) 2 = 2 ∧ qInt (1 : ℤˣ) 3 = 3 := by
  decide

/-- Isotopy and the three relations hold in the invariant tensors at `q = 1`. -/
theorem classical_vanishes {x y : List signature.Colour} {ρ : signature.Diagram ℤ}
    (hρ : ρ ∈ signature.isotopyRelations ℤ x y ∪ relations (1 : ℤˣ) x y)
    (hc : ρ ∈ webSpan ℤ x y) {s : List (Fin 3)} (hs : s ∈ classicalModel.states x) :
    stateOp classicalModel.loc ρ (Finsupp.single s 1) = 0 := by
  have hs' := List.Forall₂.length_eq hs
  rcases hρ with hρ | hρ
  · exact classicalModel_isotopy hρ hs
  · cases hρ with
    | loop e =>
      refine StateSum.stateOp_eq_zero_of_evalTerms classicalValue
        [(1, loopLayers e), (-3, [])] s
        (by simp [layerProd, sub_eq_add_neg, qInt_one_two_three, Algebra.smul_def]) ?_
      obtain rfl := List.length_eq_zero_iff.1 hs'.symm
      rcases Int.units_eq_one_or e with rfl | rfl <;> decide
    | bigon e =>
      refine StateSum.stateOp_eq_zero_of_evalTerms classicalValue
        [(1, bigonLayers e), (2, [])] s
        (by simp [layerProd, qInt_one_two_three, Algebra.smul_def]) ?_
      obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'.symm
      rcases Int.units_eq_one_or e with rfl | rfl <;> fin_cases i <;> decide
    | square e =>
      refine StateSum.stateOp_eq_zero_of_evalTerms classicalValue
        [(1, squareLayers e), (-1, [([], .cup e, []), ([e, -e], .cup e, [])]),
          (-1, [([], .cup e, []), ([e], .cup (-e), [-e])])] s
        (by simp [layerProd, layer, sub_eq_add_neg, add_assoc, Algebra.smul_def]) ?_
      obtain rfl := List.length_eq_zero_iff.1 hs'.symm
      rcases Int.units_eq_one_or e with rfl | rfl <;> decide

/-- Over `ℤ` at `q = 1` the empty web is not zero and a loop is not `-3`. -/
theorem empty_ne_zero :
    (𝟙 (⟨[]⟩ : Spider (1 : ℤˣ)) ≠ 0) ∧
      (qInt (1 : ℤˣ) 3 • 𝟙 (⟨[]⟩ : Spider (1 : ℤˣ)) ≠ (-3 : ℤ) • 𝟙 (⟨[]⟩ : Spider (1 : ℤˣ))) := by
  have key : ∀ a b : ℤ, a • 𝟙 (⟨[]⟩ : Spider (1 : ℤˣ)) = b • 𝟙 (⟨[]⟩ : Spider (1 : ℤˣ)) → a = b := by
    intro a b h
    have e : ∀ c : ℤ, c • 𝟙 (⟨[]⟩ : Spider (1 : ℤˣ)) =
        PlanarWebCategory.homMk (c • 1) (Submodule.smul_mem _ c (one_mem_cells () [])) :=
      fun c => (int_smul_eq_zsmul _ c _).symm.trans (smul_id (1 : ℤˣ) c [])
    rw [e, e] at h
    have := PlanarWebCategory.stateOp_eq_of_homMk_eq classicalModel
      (fun _ _ _ hρ hc _ hs => classical_vanishes hρ hc hs) h
      (σ := ([] : List (Fin 3))) List.Forall₂.nil
    rw [map_smul, map_smul, stateOp_one] at this
    simpa using DFunLike.congr_fun this []
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact one_ne_zero (key 1 0 (by rw [one_smul, zero_smul]; exact h))
  · rw [qInt_one_two_three.2] at h
    exact absurd (key 3 (-3) h) (by decide)

/-- A source is not zero in the spider. -/
theorem vertex_ne_zero :
    (PlanarWebCategory.homMk (layerProd ℤ [([], .vertex 1, [])])
        (prod_mem_cells (by repeat' constructor)) :
      (⟨[]⟩ : Spider (1 : ℤˣ)) ⟶ ⟨[1, 1, 1]⟩) ≠ 0 := by
  intro h
  have := PlanarWebCategory.stateOp_eq_of_homMk_eq classicalModel
    (fun _ _ _ hρ hc _ hs => classical_vanishes hρ hc hs)
    (n := 0) (hn := zero_mem _) (h.trans Hom₂.mk_zero.symm)
    (σ := ([] : List (Fin 3))) List.Forall₂.nil
  rw [layerProd, map_zero, LinearMap.zero_apply] at this
  rw [show classicalModel.loc = StateSum.locOf classicalValue from rfl,
    StateSum.stateOp_prod] at this
  have h' := DFunLike.congr_fun this [0, 1, 2]
  rw [StateSum.toFinsupp_apply] at h'
  revert h'
  decide

/-- An empty square is the sum of the two planar pairings of its legs. -/
theorem square_value (e : ℤˣ)
    (h₁ : signature.IsWeb [] [e, -e, e, -e] [([], .cup e, []), ([e, -e], .cup e, [])])
    (h₂ : signature.IsWeb [] [e, -e, e, -e] [([], .cup e, []), ([e], .cup (-e), [-e])]) :
    (PlanarWebCategory.homMk (layerProd K (squareLayers e))
        (prod_mem_cells (squareLayers_isWeb e)) : (⟨[]⟩ : Spider v) ⟶ ⟨[e, -e, e, -e]⟩) =
      PlanarWebCategory.homMk (layerProd K [([], .cup e, []), ([e, -e], .cup e, [])])
          (prod_mem_cells h₁) +
        PlanarWebCategory.homMk (layerProd K [([], .cup e, []), ([e], .cup (-e), [-e])])
          (prod_mem_cells h₂) := by
  refine Eq.trans ?_ (Hom₂.mk_add (prod_mem_cells h₁) (prod_mem_cells h₂))
  refine homMk_eq_of_mem ?_
  simpa [relations, layerProd, layer, sub_add_eq_sub_sub] using Relation.square (v := v) e

/-- A web with an elliptic face inside is reduced by the same rule: a square with two neighbouring
legs closed by an arc is `[3] + 1` times an arc. -/
theorem square_capped (e : ℤˣ) :
    PlanarWebCategory.DiagEq (relations v) [] [e, -e]
      (layerProd K (squareLayers e) * layer K [] (.cap e) [e, -e])
      ((qInt v 3 + 1) • layer K [] (.cup e) []) := by
  have mcup : layer K [] (.cup e) [] ∈ webSpan K (S := signature) [] [e, -e] :=
    ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩
  have mcap : layer K [] (.cap e) [] ∈ webSpan K (S := signature) [e, -e] [] :=
    ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩
  have mcap' : layer K [] (.cap e) [e, -e] ∈
      webSpan K (S := signature) [e, -e, e, -e] [e, -e] :=
    ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩
  have h₁ : layer K [] (.cup e) [] * layer K [e, -e] (.cup e) [] ∈
      webSpan K (S := signature) [] [e, -e, e, -e] :=
    mul_mem_cells mcup (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩)
  have h₂ : layer K [] (.cup e) [] * layer K [e] (.cup (-e)) [-e] ∈
      webSpan K (S := signature) [] [e, -e, e, -e] := by
    refine mul_mem_cells mcup (ι_mem_cells ⟨rfl, rfl, rfl, ?_⟩)
    simp [Piece.cod, isDiag_nil_iff]
  have hs : PlanarWebCategory.DiagEq (relations v) [] [e, -e, e, -e]
      (layerProd K (squareLayers e))
      (layer K [] (.cup e) [] * layer K [e, -e] (.cup e) [] +
        layer K [] (.cup e) [] * layer K [e] (.cup (-e)) [-e]) :=
    PlanarWebCategory.diagEq_of_rel (by rw [sub_add_eq_sub_sub]; exact Relation.square e)
      (prod_mem_cells (squareLayers_isWeb e)) (add_mem h₁ h₂)
  have hx := (PlanarWebCategory.DiagEq.refl (rel := relations v) mcup).mul
    (PlanarWebCategory.diagEq_exchange (rel := relations v) mcup mcap).symm
  have hl : PlanarWebCategory.DiagEq (relations v) [] []
      (layer K [] (.cup e) [] * layer K [] (.cap e) []) (qInt v 3 • 1) :=
    PlanarWebCategory.diagEq_of_rel
      (by simpa [relations, loopLayers, layerProd, layer] using Relation.loop (v := v) e)
      (mul_mem_cells mcup mcap) (Submodule.smul_mem _ _ (one_mem_cells () _))
  have hz := (PlanarWebCategory.DiagEq.refl (rel := relations v) mcup).mul
    ((PlanarWebCategory.diagEq_zigzagRight (rel := relations v) e).whisk [] [-e])
  refine (hs.mul (PlanarWebCategory.DiagEq.refl mcap')).trans ?_
  rw [add_mul, add_smul, one_smul]
  refine PlanarWebCategory.DiagEq.add ?_ ?_
  · refine PlanarWebCategory.DiagEq.trans ?_ ((hl.mul (PlanarWebCategory.DiagEq.refl mcup)).trans
      (PlanarWebCategory.DiagEq.of_eq (mul_mem_cells (Submodule.smul_mem _ _ (one_mem_cells () _))
        mcup) (by simp)))
    simpa [whisk_ι, layer, mul_assoc] using hx
  · simpa [whisk_ι, layer, mul_assoc] using hz

/-- The dual of a strand is the strand of the opposite sign. -/
theorem nonempty_exactPairing (e : ℤˣ) :
    Nonempty (ExactPairing (PlanarWebCategory.ofColour (relations v) (-e))
      (PlanarWebCategory.ofColour (relations v) e)) :=
  ⟨PlanarWebCategory.strandPairing (relations v) e⟩

/-- A vertex whose first leg is bent over to the last place is the vertex. -/
theorem vertex_rotated (e : ℤˣ)
    (h : signature.IsWeb [] [e, e, e] [([], .cup (-e), []), ([-e], .vertex e, [e]),
      ([], .cap (-e), [e, e, e])])
    (h' : signature.IsWeb [] [e, e, e] [([], .vertex e, [])]) :
    (PlanarWebCategory.homMk (layerProd K [([], .cup (-e), []), ([-e], .vertex e, [e]),
        ([], .cap (-e), [e, e, e])]) (prod_mem_cells h) : (⟨[]⟩ : Spider v) ⟶ ⟨[e, e, e]⟩) =
      PlanarWebCategory.homMk (layerProd K [([], .vertex e, [])]) (prod_mem_cells h') :=
  Hom₂.mk_eq_mk_iff.2 (mem_ideal_of_mem (R := PlanarWebCategory.allRelations (relations v))
    (Or.inl ⟨_, _, IsotopyMove.turn (S := signature) e e [e, e] rfl, rfl⟩)
    (sub_mem (prod_mem_cells h) (prod_mem_cells h')))

/-- The sum of the signs of a word is kept modulo three by every web. -/
theorem isWeb_signSum {s t : List signature.Colour} {d : List signature.Layer}
    (h : signature.IsWeb s t d) :
    (3 : ℤ) ∣ (t.map fun e : ℤˣ => (e : ℤ)).sum - (s.map fun e : ℤˣ => (e : ℤ)).sum := by
  induction d generalizing s with
  | nil => simp [isDiag_nil_iff.1 h]
  | cons l d ih =>
    obtain ⟨-, -, rfl, hd⟩ := isDiag_cons_iff.1 h
    have hd' := ih hd
    obtain ⟨a, p, b⟩ := l
    rcases p with e | e | e <;> simp [Piece.dom, Piece.cod] at hd' ⊢ <;> omega

/-- No web leaves the empty word for a single strand: that web space is zero. -/
theorem subsingleton_one_strand (e : ℤˣ) :
    Subsingleton ((⟨[]⟩ : Spider v) ⟶ ⟨[e]⟩) := by
  have h0 : (webSpan K (S := signature) [] [e]) = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro m ⟨d, hd, -⟩
    have := isWeb_signSum hd
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp at this
  refine ⟨fun f g => ?_⟩
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk g
  refine Hom₂.mk_congr ?_
  rw [(Submodule.eq_bot_iff _).1 h0 m hm, (Submodule.eq_bot_iff _).1 h0 n hn]

section Field

variable {K : Type} [Field K] (q : Kˣ)

/-- Over a field, at every parameter, a scalar multiple of straight strands in the spider
determines the scalar. -/
theorem scalar_injective (l : List signature.Colour) {a b : K}
    (h : a • 𝟙 (⟨l⟩ : Spider q) = b • 𝟙 (⟨l⟩ : Spider q)) : a = b := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∈ (Skein.A2Layers.strands q).states l := by
    refine ⟨l.map fun c => (Skein.A2Layers.upOf c, 0), (Skein.A2Layers.mem_states q).2 ?_⟩
    simp [Skein.A2Layers.letters, Skein.A2Layers.ups]
  rw [smul_id, smul_id] at h
  have := PlanarWebCategory.stateOp_eq_of_homMk_eq (Skein.A2Layers.strands q)
    (fun _ _ _ hρ hc _ hs => Skein.A2Layers.stateOp_eq_zero_of_relation q hρ hc hs) h hσ
  rw [map_smul, map_smul, stateOp_one] at this
  simpa using DFunLike.congr_fun this σ

/-- Over a field, at every parameter, `-[2]` is the only value of a bigon. -/
theorem hasValue_bigon_iff (e : ℤˣ) {c : K} :
    Spider.HasValue q (bigon e) c ↔ c = -qInt q 2 :=
  ⟨fun h => scalar_injective q [e] (h.symm.trans (hasValue_bigon q e)),
    fun h => h ▸ hasValue_bigon q e⟩

/-- Over a field the two planar pairings of the legs of a square are independent in the spider. -/
theorem pairings_independent (e : ℤˣ) {a b : K}
    (h₁ : signature.IsWeb [] [e, -e, e, -e] [([], .cup e, []), ([e, -e], .cup e, [])])
    (h₂ : signature.IsWeb [] [e, -e, e, -e] [([], .cup e, []), ([e], .cup (-e), [-e])])
    (h : a • (PlanarWebCategory.homMk (layerProd K [([], .cup e, []), ([e, -e], .cup e, [])])
          (prod_mem_cells h₁) : (⟨[]⟩ : Spider q) ⟶ ⟨[e, -e, e, -e]⟩) +
        b • PlanarWebCategory.homMk (layerProd K [([], .cup e, []), ([e], .cup (-e), [-e])])
          (prod_mem_cells h₂) = 0) : a = 0 ∧ b = 0 := by
  have h' := (Hom₂.mk_add (Submodule.smul_mem _ a (prod_mem_cells h₁))
      (Submodule.smul_mem _ b (prod_mem_cells h₂))).trans
    ((congrArg₂ (· + ·) (Hom₂.mk_smul a (prod_mem_cells h₁))
      (Hom₂.mk_smul b (prod_mem_cells h₂))).trans (h.trans Hom₂.mk_zero.symm))
  have := PlanarWebCategory.stateOp_eq_of_homMk_eq (s := (⟨[]⟩ : Spider q))
    (t := ⟨[e, -e, e, -e]⟩) (Skein.A2Layers.strands q)
    (fun _ _ _ hρ hc _ hs => Skein.A2Layers.stateOp_eq_zero_of_relation q hρ hc hs)
    (n := 0) (hn := zero_mem _) h' (σ := []) List.Forall₂.nil
  rw [map_add, map_smul, map_smul, map_zero, LinearMap.zero_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply] at this
  erw [Skein.A2Layers.stateOp_layerProd q h₁ List.Forall₂.nil,
    Skein.A2Layers.stateOp_layerProd q h₂ List.Forall₂.nil] at this
  rcases Int.units_eq_one_or e with rfl | rfl
  · have e₁ := DFunLike.congr_fun this
      [(true, 0), (false, 2), (true, 1), (false, 1)]
    have e₂ := DFunLike.congr_fun this
      [(true, 0), (false, 1), (true, 1), (false, 2)]
    simp [Skein.A2Layers.strip, Skein.A2Layers.stripPiece, Skein.A2Layers.upOf,
      Skein.A2Layers.amp, Skein.A2Layers.stepAt, Skein.A2Layers.loc, Skein.A2Layers.qWeights,
      Skein.A2Layers.arcWeight, Fin.sum_univ_three, Skein.A2Layers.Kind.dom,
      Finsupp.mapDomain_add, Finsupp.mapDomain_single] at e₁ e₂
    exact ⟨e₁, e₂⟩
  · have e₁ := DFunLike.congr_fun this
      [(false, 0), (true, 2), (false, 1), (true, 1)]
    have e₂ := DFunLike.congr_fun this
      [(false, 0), (true, 1), (false, 1), (true, 2)]
    simp [Skein.A2Layers.strip, Skein.A2Layers.stripPiece, Skein.A2Layers.upOf,
      Skein.A2Layers.amp, Skein.A2Layers.stepAt, Skein.A2Layers.loc, Skein.A2Layers.qWeights,
      Skein.A2Layers.arcWeight, Fin.sum_univ_three, Skein.A2Layers.Kind.dom,
      Finsupp.mapDomain_add, Finsupp.mapDomain_single] at e₁ e₂
    exact ⟨e₁, e₂⟩

/-- Six weight paths with the letters `+++---` return to the origin. -/
theorem card_path_six : Nat.card (A2Layers.WordPath ([1, 1, 1, -1, -1, -1] : List ℤˣ)) = 6 := by
  let f (a : {a : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 // A2Layers.Fits 0 [(true, a.1),
      (true, a.2.1), (true, a.2.2.1), (false, a.2.2.2.1), (false, a.2.2.2.2.1),
      (false, a.2.2.2.2.2)] 0}) : A2Layers.WordPath ([1, 1, 1, -1, -1, -1] : List ℤˣ) :=
    ⟨_, by simp [A2Layers.letters, A2Layers.ups, A2Layers.upOf], a.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (by simpa [f, Prod.ext_iff] using h), fun ⟨π, h, hπ⟩ => ?_⟩
    match π, h, hπ with
    | [(true, a), (true, b), (true, c), (false, d), (false, e), (false, g)], _, hπ =>
      exact ⟨⟨(a, b, c, d, e, g), hπ⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  simp only [A2Layers.Fits, Prod.le_def]
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- The web space of `+++---` has dimension six, the number of basis webs in the source's
example. -/
theorem finrank_hom_six :
    Module.finrank K ((⟨[]⟩ : Spider q) ⟶ ⟨([1, 1, 1, -1, -1, -1] : List ℤˣ)⟩) = 6 :=
  (Module.finrank_eq_nat_card_basis (Module.Basis.mk (A2Layers.linearIndependent_basisWeb q _)
    (A2Layers.span_basisWeb q _).ge)).trans <|
    (Nat.card_congr (Equiv.ofBijective _ A2Layers.pathOf_bijective)).trans card_path_six

end Field

end Skein.A2.Sanity
