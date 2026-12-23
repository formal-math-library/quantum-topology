/-
Checks of the presentation of the B2 spider.
-/
import Canon.Skein.Spider.B2Spider
import Canon.Lemmas.WebCategory.Invariants
import Canon.Lemmas.Skein.Spider.B2.Model
import Canon.Lemmas.Skein.Spider.B2.CrossTriangle

/-!
# The B2 spider: values, models and the relations derived from the presentation

In the spider a loop, a bigon, a lollipop and a triangle have the source's values and a flip of
`H - A` changes nothing.  At a parameter `q` that is no root of unity the invariant tensors of
`U_q(sp₄)` show that loops and bigon have no other values, that no non-zero scalar kills the empty
web and that the values satisfy the identity `d₁² - d₁ = [2]² d₂` of a closed flip.  Every state
sum that respects the relations gives the circles and the theta web these values.  The source's
relations of a tetravalent vertex with an arc, of a bigon and of a triangle of tetravalent
vertices follow.  At `q = 1` the relations hold for invariant tensors of `sp₄` over `ℤ`, in which
the two pairings of four legs and the two positions of `H` differ.  The set of relations is
listed: it has members at five boundaries only and depends on `v ^ 2` alone.
-/

namespace Skein.B2.Sanity

open CategoryTheory MonoidalCategory PresentedBicategory PlanarWebSignature QuantumGroup Strand

variable {K : Type} [CommRing K] (v : Kˣ)

/-- The flip is imposed on `H - A`. -/
theorem flip_mem :
    rotated K (layerProd K hLayers - layerProd K aLayers) -
        (layerProd K hLayers - layerProd K aLayers) ∈
      relations v [] [single, single, single, single] :=
  Relation.flip

/-- A member of the relations vanishes in the spider. -/
theorem homMk_eq_of_relation {s t : Spider v} {m n : signature.Diagram K}
    {hm : m ∈ webSpan K s.word t.word} {hn : n ∈ webSpan K s.word t.word}
    (h : Relation v s.word t.word (m - n)) :
    (PlanarWebCategory.homMk m hm : s ⟶ t) = PlanarWebCategory.homMk n hn :=
  Hom₂.mk_eq_mk_iff.2 (mem_ideal_of_mem (R := PlanarWebCategory.allRelations (relations v))
    (Or.inr h) (sub_mem hm hn))

/-- A scalar multiple of straight strands. -/
theorem smul_id (c : K) (l : List signature.Colour) :
    c • 𝟙 (⟨l⟩ : Spider v) =
      PlanarWebCategory.homMk (c • 1) (Submodule.smul_mem _ c (one_mem_cells () l)) :=
  (Hom₂.mk_smul c (one_mem_cells () l)).symm

/-- In the spider a single loop is `-[2][6]/[3]`, in the source's `q = v ^ 2` the value
`-(q² + q + q⁻¹ + q⁻²)`. -/
theorem singleLoop_value
    (hl : signature.IsWeb [] [] [([], .cup single, []), ([], .cap single, [])]) :
    (PlanarWebCategory.homMk (layerProd K [([], .cup single, []), ([], .cap single, [])])
        (prod_mem_cells hl) : (⟨[]⟩ : Spider v) ⟶ ⟨[]⟩) =
      (-(((v ^ (4 : ℤ) : Kˣ) : K) + ((v ^ (2 : ℤ) : Kˣ) : K) + ((v ^ (-2 : ℤ) : Kˣ) : K) +
        ((v ^ (-4 : ℤ) : Kˣ) : K))) • 𝟙 (⟨[]⟩ : Spider v) := by
  rw [smul_id]
  refine homMk_eq_of_relation v (s := ⟨[]⟩) (t := ⟨[]⟩) ?_
  rw [neg_smul, sub_neg_eq_add]
  simpa [layerProd, layer] using Relation.singleLoop (v := v)

/-- In the spider a double loop is `[5][6]/([2][3])`, in the source's `q = v ^ 2` the value
`q³ + q + 1 + q⁻¹ + q⁻³`. -/
theorem doubleLoop_value
    (hd : signature.IsWeb [] [] [([], .cup double, []), ([], .cap double, [])]) :
    (PlanarWebCategory.homMk (layerProd K [([], .cup double, []), ([], .cap double, [])])
        (prod_mem_cells hd) : (⟨[]⟩ : Spider v) ⟶ ⟨[]⟩) =
      (((v ^ (6 : ℤ) : Kˣ) : K) + ((v ^ (2 : ℤ) : Kˣ) : K) + 1 + ((v ^ (-2 : ℤ) : Kˣ) : K) +
        ((v ^ (-6 : ℤ) : Kˣ) : K)) • 𝟙 (⟨[]⟩ : Spider v) := by
  rw [smul_id]
  refine homMk_eq_of_relation v (s := ⟨[]⟩) (t := ⟨[]⟩) ?_
  simpa [layerProd, layer] using Relation.doubleLoop (v := v)

/-- Two loops side by side, joined as a tensor product, multiply their values. -/
theorem singleLoop_tensor
    (hl : signature.IsWeb [] [] [([], .cup single, []), ([], .cap single, [])]) :
    let f : (⟨[]⟩ : Spider v) ⟶ ⟨[]⟩ :=
      PlanarWebCategory.homMk (layerProd K [([], .cup single, []), ([], .cap single, [])])
        (prod_mem_cells hl)
    f ⊗ₘ f = (((v ^ (4 : ℤ) : Kˣ) : K) + ((v ^ (2 : ℤ) : Kˣ) : K) + ((v ^ (-2 : ℤ) : Kˣ) : K) +
      ((v ^ (-4 : ℤ) : Kˣ) : K)) ^ 2 • 𝟙 ((⟨[]⟩ : Spider v) ⊗ ⟨[]⟩) := by
  intro f
  rw [show f = _ from singleLoop_value v hl, tensorHom_def]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    smul_smul, neg_mul_neg, sq]

/-- A vertex with its two single legs stitched together vanishes: the lollipop is zero. -/
theorem lollipop_zero :
    (PlanarWebCategory.homMk (layerProd K lollipopLayers)
        (prod_mem_cells (show signature.IsWeb [] [double] lollipopLayers by repeat' constructor)) :
          (⟨[]⟩ : Spider v) ⟶ ⟨[double]⟩) = 0 := by
  refine (homMk_eq_of_relation v (hn := zero_mem _) ?_).trans Hom₂.mk_zero
  rw [sub_zero]
  exact Relation.lollipop

/-- An empty triangle of single strands vanishes. -/
theorem triangle_zero :
    (PlanarWebCategory.homMk (layerProd K triangleLayers)
        (prod_mem_cells
          (show signature.IsWeb [] [double, double, double] triangleLayers by repeat' constructor)) :
          (⟨[]⟩ : Spider v) ⟶ ⟨[double, double, double]⟩) = 0 := by
  refine (homMk_eq_of_relation v (hn := zero_mem _) ?_).trans Hom₂.mk_zero
  rw [sub_zero]
  exact Relation.triangle

/-- In the spider a bigon is `-[2]²` times its double strand. -/
theorem bigon_value (hb : signature.IsWeb [double] [double] bigonLayers) :
    (PlanarWebCategory.homMk (layerProd K bigonLayers) (prod_mem_cells hb) :
        (⟨[double]⟩ : Spider v) ⟶ ⟨[double]⟩) =
      (-qInt v 2 ^ 2) • 𝟙 (⟨[double]⟩ : Spider v) := by
  refine (homMk_eq_of_relation v (hn := Submodule.smul_mem _ _ (one_mem_cells () _)) ?_).trans
    (Hom₂.mk_smul _ (one_mem_cells () _))
  simpa using Relation.bigon (v := v)

/-- In the spider turning `H - A` by one leg changes nothing. -/
theorem flip_value
    (hr : rotated K (layerProd K hLayers - layerProd K aLayers) ∈
      webSpan K (S := signature) [] [single, single, single, single])
    (hx : layerProd K hLayers - layerProd K aLayers ∈
      webSpan K (S := signature) [] [single, single, single, single]) :
    (PlanarWebCategory.homMk (rotated K (layerProd K hLayers - layerProd K aLayers)) hr :
        (⟨[]⟩ : Spider v) ⟶ ⟨[single, single, single, single]⟩) =
      PlanarWebCategory.homMk (layerProd K hLayers - layerProd K aLayers) hx :=
  homMk_eq_of_relation v Relation.flip

/-- At a parameter that is no root of unity a value of a picture in the spider is the one that
the relations give. -/
theorem scalar_eq {K : Type} [Field K] (q : Kˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    {s : Spider q} {a : signature.Diagram K} {c b : K} {ha : a ∈ webSpan K s.word s.word}
    (h : (PlanarWebCategory.homMk a ha : s ⟶ s) = c • 𝟙 s)
    (hb : Relation q s.word s.word (a - b • 1)) (σ : List Label)
    (hσ : List.Forall₂ Allowed s.word σ) : c = b := by
  have : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) := ⟨hq⟩
  have e₁ := PlanarWebCategory.stateOp_eq_of_homMk_eq (model q) (fun x y ρ hρ _ u hu => by
    rcases hρ with ⟨d, d', hd, rfl⟩ | hρ
    · rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      exact stateOp_isotopyMove q hd hu
    · exact stateOp_relation q hρ hu)
    (h.trans (Hom₂.mk_smul _ (one_mem_cells () _)).symm) (σ := σ) hσ
  have e₂ := stateOp_relation q hb (s := σ) hσ
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, e₁] at e₂
  have e₃ := DFunLike.congr_fun e₂ σ
  simpa [stateOp_one] using e₃

/-- At a parameter that is no root of unity a single loop is a multiple of the empty web only by
`-[2][6]/[3]`. -/
theorem singleLoop_scalar {K : Type} [Field K] (q : Kˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (c : K)
    (hl : signature.IsWeb [] [] [([], .cup single, []), ([], .cap single, [])])
    (h : (PlanarWebCategory.homMk (layerProd K [([], .cup single, []), ([], .cap single, [])])
        (prod_mem_cells hl) : (⟨[]⟩ : Spider q) ⟶ ⟨[]⟩) = c • 𝟙 (⟨[]⟩ : Spider q)) :
    c = -(((q ^ (4 : ℤ) : Kˣ) : K) + ((q ^ (2 : ℤ) : Kˣ) : K) + ((q ^ (-2 : ℤ) : Kˣ) : K) +
      ((q ^ (-4 : ℤ) : Kˣ) : K)) :=
  scalar_eq q hq h
    (by rw [neg_smul, sub_neg_eq_add]; simpa [layerProd, layer] using Relation.singleLoop (v := q))
    [] List.Forall₂.nil

/-- At a parameter that is no root of unity a double loop is a multiple of the empty web only by
`[5][6]/([2][3])`. -/
theorem doubleLoop_scalar {K : Type} [Field K] (q : Kˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (c : K)
    (hl : signature.IsWeb [] [] [([], .cup double, []), ([], .cap double, [])])
    (h : (PlanarWebCategory.homMk (layerProd K [([], .cup double, []), ([], .cap double, [])])
        (prod_mem_cells hl) : (⟨[]⟩ : Spider q) ⟶ ⟨[]⟩) = c • 𝟙 (⟨[]⟩ : Spider q)) :
    c = ((q ^ (6 : ℤ) : Kˣ) : K) + ((q ^ (2 : ℤ) : Kˣ) : K) + 1 + ((q ^ (-2 : ℤ) : Kˣ) : K) +
      ((q ^ (-6 : ℤ) : Kˣ) : K) :=
  scalar_eq q hq h (by simpa [layerProd, layer] using Relation.doubleLoop (v := q))
    [] List.Forall₂.nil

/-- At a parameter that is no root of unity a bigon is a multiple of a double strand only by
`-[2]²`. -/
theorem bigon_scalar {K : Type} [Field K] (q : Kˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (c : K)
    (hb : signature.IsWeb [double] [double] bigonLayers)
    (h : (PlanarWebCategory.homMk (layerProd K bigonLayers) (prod_mem_cells hb) :
        (⟨[double]⟩ : Spider q) ⟶ ⟨[double]⟩) = c • 𝟙 (⟨[double]⟩ : Spider q)) :
    c = -qInt q 2 ^ 2 :=
  scalar_eq q hq h (by rw [neg_smul, sub_neg_eq_add]; exact Relation.bigon) [4]
    (List.Forall₂.cons (by decide) List.Forall₂.nil)

/-- At a parameter that is no root of unity no non-zero scalar kills the empty web. -/
theorem scalar_id_eq_zero {K : Type} [Field K] (q : Kˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (c : K)
    (h : c • 𝟙 (⟨[]⟩ : Spider q) = 0) : c = 0 := by
  have hl : signature.IsWeb [] [] [([], .cup single, []), ([], .cap single, [])] := by
    repeat' constructor
  have e := singleLoop_value q hl
  let d : K := -(((q ^ (4 : ℤ) : Kˣ) : K) + ((q ^ (2 : ℤ) : Kˣ) : K) + ((q ^ (-2 : ℤ) : Kˣ) : K) +
    ((q ^ (-4 : ℤ) : Kˣ) : K))
  have := singleLoop_scalar q hq (d + c) hl (by
    rw [add_smul, h, add_zero]
    exact e)
  simpa [d] using this

/-- A table of weighted states as a list-valued operator. -/
def table (l : List (Fin 5 × Fin 5 × ℤ)) : List (ℤ × List (Fin 5)) :=
  l.map fun x => (x.2.2, [x.1, x.2.1])

/-- The invariant pairing of the five-dimensional space. -/
def fiveForm : List (Fin 5 × Fin 5 × ℤ) :=
  [(0, 4, 1), (1, 3, -1), (2, 2, 1), (3, 1, -1), (4, 0, 1)]

/-- The symplectic copairing of the four-dimensional space. -/
def fourForm : List (Fin 5 × Fin 5 × ℤ) :=
  [(0, 3, -1), (1, 2, 1), (2, 1, -1), (3, 0, 1)]

/-- The invariant tensor of two fours and a five. -/
def tensor : List (Fin 5 × Fin 5 × Fin 5 × ℤ) :=
  [(0, 1, 4, -2), (0, 2, 3, 2), (0, 3, 2, -1), (1, 0, 4, 2), (1, 2, 2, -1), (1, 3, 1, 1),
    (2, 0, 3, -2), (2, 1, 2, 1), (2, 3, 0, -1), (3, 0, 2, 1), (3, 1, 1, -1), (3, 2, 0, 1)]

/-- The classical invariant tensors of `sp₄`, with the signs of the symplectic rotation. -/
def classicalValue : signature.Piece → List (Fin 5) → List (ℤ × List (Fin 5))
  | .cup .single, _ => table fourForm
  | .cup .double, _ => table fiveForm
  | .cap .single, [a, b] =>
      (fourForm.filter fun x => x.1 = a ∧ x.2.1 = b).map fun x => (-x.2.2, [])
  | .cap .double, [a, b] =>
      (fiveForm.filter fun x => x.1 = a ∧ x.2.1 = b).map fun x => (x.2.2, [])
  | .cap _, _ => []
  | .vertex i, _ =>
      tensor.map fun x => (if i = 1 then -x.2.2.2 else x.2.2.2,
        [x.1, x.2.1, x.2.2.1].rotate i.val)

/-- The labels allowed on a strand. -/
def allowed : Strand → Fin 5 → Prop
  | .single, a => a ≠ 4
  | .double, _ => True

instance : DecidableRel allowed := fun c a => by
  cases c <;> unfold allowed <;> infer_instance

/-- The strand model of `sp₄` at `q = 1`. -/
noncomputable def classicalModel :
    StrandModel ℤ Piece.dom (Piece.cod (S := signature)) (Fin 5) where
  ok := allowed
  loc := StateSum.locOf classicalValue
  loc_mem p t ht := by
    have key : ∀ q ∈ classicalValue p t, List.Forall₂ allowed p.cod q.2 := by
      intro q hq
      rcases p with c | c | i
      · cases c <;>
          simp only [classicalValue, table, fourForm, fiveForm, List.map_cons, List.map_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hq <;>
          rcases hq with rfl | rfl | rfl | rfl | rfl <;>
          simp [Piece.cod, allowed]
      · have hl := List.Forall₂.length_eq ht
        match t, hl, hq with
        | [a, b], _, hq =>
          cases c <;> simp only [classicalValue, List.mem_map] at hq <;>
            obtain ⟨x, -, rfl⟩ := hq <;> exact List.Forall₂.nil
      · simp only [classicalValue, tensor, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          fin_cases i <;> simp [Piece.cod, allowed]
    rw [StateSum.locOf, StateSum.toFinsupp]
    refine list_sum_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact Finsupp.single_mem_supported ℤ _ (key q hq)

/-- Isotopy and all relations hold in the invariant tensors at `q = 1`. -/
theorem classical_vanishes {x y : List signature.Colour} {ρ : signature.Diagram ℤ}
    (hρ : ρ ∈ signature.isotopyRelations ℤ x y ∪ relations (1 : ℤˣ) x y)
    {s : List (Fin 5)} (hs : s ∈ classicalModel.states x) :
    stateOp classicalModel.loc ρ (Finsupp.single s 1) = 0 := by
  have hs' := (List.Forall₂.length_eq hs).symm
  rcases hρ with ⟨u, w, hm, rfl⟩ | hρ
  · cases hm with
    | exchange a p b p' c =>
      refine classicalModel.stateOp_exch (act := fun _ _ => ()) (reg := fun _ => ()) (a := ())
        (y := a ++ p.cod ++ b ++ p'.cod ++ c)
        ⟨a, p, b, p', c, ⟨rfl, rfl, by simp [List.append_assoc], rfl, rfl,
          by simp [List.append_assoc], by simp [isDiag_nil_iff]⟩, ⟨rfl, rfl,
          by simp [List.append_assoc], rfl, rfl, by simp [List.append_assoc],
          by simp [isDiag_nil_iff]⟩, ?_⟩ hs
      simp [layerProd]
    | zigzagLeft c =>
      refine StateSum.stateOp_eq_zero_of_evalTerms classicalValue
        [(1, [([], .cup c, [c]), ([c], .cap (signature.dual c), [])]), (-1, [])] s
        (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
      obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
      have hi : allowed c i := (List.forall₂_cons.1 hs).1
      cases c <;> fin_cases i <;> first | decide | simp [allowed] at hi
    | zigzagRight c =>
      refine StateSum.stateOp_eq_zero_of_evalTerms classicalValue
        [(1, [([c], .cup (signature.dual c), []), ([], .cap c, [c])]), (-1, [])] s
        (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
      obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
      have hi : allowed c i := (List.forall₂_cons.1 hs).1
      cases c <;> fin_cases i <;> first | decide | simp [allowed] at hi
    | turn i c t h =>
      obtain rfl := List.length_eq_zero_iff.1 hs'
      refine StateSum.stateOp_eq_zero_of_evalTerms classicalValue
        [(1, [([], .cup c, []), ([c], .vertex i, [c]), ([], .cap c, t ++ [c])]),
          (-1, [([], .vertex (i + 1), [])])] []
        (by simp [layerProd, sub_eq_add_neg, Algebra.smul_def]) ?_
      fin_cases i <;> obtain ⟨rfl, rfl⟩ := List.cons.inj h.symm <;> decide
  · cases hρ with
    | singleLoop =>
      refine StateSum.stateOp_eq_zero_of_evalTerms classicalValue
        [(1, [([], .cup single, []), ([], .cap single, [])]), (4, [])] s
        (by simp [layer, Algebra.smul_def]) ?_
      obtain rfl := List.length_eq_zero_iff.1 hs'
      decide
    | doubleLoop =>
      refine StateSum.stateOp_eq_zero_of_evalTerms classicalValue
        [(1, [([], .cup double, []), ([], .cap double, [])]), (-5, [])] s
        (by simp [layer, sub_eq_add_neg, Algebra.smul_def]) ?_
      obtain rfl := List.length_eq_zero_iff.1 hs'
      decide
    | lollipop =>
      refine StateSum.stateOp_eq_zero_of_evalTerms classicalValue [(1, lollipopLayers)] s
        (by simp [layerProd, Algebra.smul_def]) ?_
      obtain rfl := List.length_eq_zero_iff.1 hs'
      decide
    | bigon =>
      refine StateSum.stateOp_eq_zero_of_evalTerms classicalValue
        [(1, bigonLayers), (4, [])] s
        (by simp [layerProd, show qInt (1 : ℤˣ) 2 = 2 by decide, Algebra.smul_def]) ?_
      obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hs'
      fin_cases i <;> decide
    | triangle =>
      refine StateSum.stateOp_eq_zero_of_evalTerms classicalValue [(1, triangleLayers)] s
        (by simp [layerProd, Algebra.smul_def]) ?_
      obtain rfl := List.length_eq_zero_iff.1 hs'
      decide
    | flip =>
      refine StateSum.stateOp_eq_zero_of_evalTerms classicalValue
        [(1, ([], .cup single, []) :: (whiskLayers [single] [single] hLayers ++
            [([], .cap single, [single, single, single, single])])),
          (-1, ([], .cup single, []) :: (whiskLayers [single] [single] aLayers ++
            [([], .cap single, [single, single, single, single])])),
          (-1, hLayers), (1, aLayers)] s
        (by simp [rotated, crossWeb, layerProd, layer, hLayers, aLayers, whiskLayers,
          sub_eq_add_neg, mul_add, add_mul, mul_assoc, Algebra.smul_def]; abel) ?_
      obtain rfl := List.length_eq_zero_iff.1 hs'
      decide +kernel

/-- Over `ℤ` at `q = 1` straight strands are not zero. -/
theorem id_ne_zero : 𝟙 (⟨[]⟩ : Spider (1 : ℤˣ)) ≠ 0 := by
  intro h
  have := PlanarWebCategory.stateOp_eq_of_homMk_eq classicalModel
    (fun _ _ _ hρ _ _ hs => classical_vanishes hρ hs) (m := 1) (n := 0)
    (hm := one_mem_cells () _) (hn := zero_mem _) (h.trans Hom₂.mk_zero.symm)
    (σ := ([] : List (Fin 5))) List.Forall₂.nil
  rw [stateOp_one, map_zero] at this
  simpa using DFunLike.congr_fun this []

/-- The square of `[2]` in powers of `v`. -/
theorem qInt_two_sq : qInt v 2 ^ 2 = ((v ^ (2 : ℤ) : Kˣ) : K) + 2 + ((v ^ (-2 : ℤ) : Kˣ) : K) := by
  have e : qInt v 2 = ((v ^ (1 : ℤ) : Kˣ) : K) + ((v ^ (-1 : ℤ) : Kˣ) : K) := by
    simp [qInt, show Int.sign 2 = 1 from rfl, Finset.sum_range_succ]
  have h₁ : ((v ^ (1 : ℤ) : Kˣ) : K) * ((v ^ (-1 : ℤ) : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, ← zpow_add]; simp
  have h₂ : ((v ^ (2 : ℤ) : Kˣ) : K) = ((v ^ (1 : ℤ) : Kˣ) : K) ^ 2 := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]; rfl
  have h₃ : ((v ^ (-2 : ℤ) : Kˣ) : K) = ((v ^ (-1 : ℤ) : Kˣ) : K) ^ 2 := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]; rfl
  rw [e, h₂, h₃, add_sq, mul_assoc, h₁, mul_one]

/-- Rotation: the vertex bent over by its first leg is the vertex in the next position. -/
theorem vertex_rotated
    (hl : layer K [] (.cup single) [] * (layer K [single] (.vertex (0 : Fin 3)) [single] *
        layer K [] (.cap single) [single, double, single]) ∈
      webSpan K (S := signature) [] [single, double, single])
    (hv : layer K [] (.vertex (1 : Fin 3)) [] ∈
      webSpan K (S := signature) [] [single, double, single]) :
    (PlanarWebCategory.homMk (layer K [] (.cup single) [] *
        (layer K [single] (.vertex (0 : Fin 3)) [single] *
          layer K [] (.cap single) [single, double, single])) hl :
          (⟨[]⟩ : Spider v) ⟶ ⟨[single, double, single]⟩) =
      PlanarWebCategory.homMk (layer K [] (.vertex (1 : Fin 3)) []) hv :=
  ((diagEq_turn v 0 single [single, double] rfl hl hv).cast rfl rfl).mk_eq

/-- The closed flip at a parameter that is no root of unity: the multiples `c₁`, `c₂` and `b`
of straight strands to which a single loop, a double loop and a bigon are equal satisfy
`c₁² - c₁ = -b c₂`, that is `d₁² - d₁ = [2]² d₂`. -/
theorem closed_flip {K : Type} [Field K] (q : Kˣ) (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (c₁ c₂ b : K)
    (hl : signature.IsWeb [] [] [([], .cup single, []), ([], .cap single, [])])
    (hd : signature.IsWeb [] [] [([], .cup double, []), ([], .cap double, [])])
    (hb : signature.IsWeb [double] [double] bigonLayers)
    (h₁ : (PlanarWebCategory.homMk (layerProd K [([], .cup single, []), ([], .cap single, [])])
        (prod_mem_cells hl) : (⟨[]⟩ : Spider q) ⟶ ⟨[]⟩) = c₁ • 𝟙 (⟨[]⟩ : Spider q))
    (h₂ : (PlanarWebCategory.homMk (layerProd K [([], .cup double, []), ([], .cap double, [])])
        (prod_mem_cells hd) : (⟨[]⟩ : Spider q) ⟶ ⟨[]⟩) = c₂ • 𝟙 (⟨[]⟩ : Spider q))
    (h₃ : (PlanarWebCategory.homMk (layerProd K bigonLayers) (prod_mem_cells hb) :
        (⟨[double]⟩ : Spider q) ⟶ ⟨[double]⟩) = b • 𝟙 (⟨[double]⟩ : Spider q)) :
    c₁ ^ 2 - c₁ = -(b * c₂) := by
  rw [singleLoop_scalar q hq c₁ hl h₁, doubleLoop_scalar q hq c₂ hd h₂,
    bigon_scalar q hq b hb h₃, qInt_two_sq]
  have h₀ : (q : K) ≠ 0 := q.ne_zero
  simp only [Units.val_zpow_eq_zpow_val]
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- An arc on two neighbouring legs of `H - A` leaves `q² + q + q⁻¹ + q⁻²` times an arc, in the
source's `q = v ^ 2`. -/
theorem tetravalent_capped
    (hx : (layerProd K hLayers - layerProd K aLayers) * layer K [] (.cap single) [single, single] ∈
      webSpan K (S := signature) [] [single, single])
    (hc : layer (S := signature) K [] (.cup single) [] ∈
      webSpan K (S := signature) [] [single, single]) :
    (PlanarWebCategory.homMk
        ((layerProd K hLayers - layerProd K aLayers) * layer K [] (.cap single) [single, single])
        hx : (⟨[]⟩ : Spider v) ⟶ ⟨[single, single]⟩) =
      (((v ^ (4 : ℤ) : Kˣ) : K) + ((v ^ (2 : ℤ) : Kˣ) : K) + ((v ^ (-2 : ℤ) : Kˣ) : K) +
          ((v ^ (-4 : ℤ) : Kˣ) : K)) •
        (PlanarWebCategory.homMk (layer K [] (.cup single) []) hc :
          (⟨[]⟩ : Spider v) ⟶ ⟨[single, single]⟩) := by
  exact (Eq.trans (Hom₂.mk_congr rfl) (crossWeb_cap v).mk_eq).trans
    ((Hom₂.mk_smul _ hc).trans (congrArg _ (Hom₂.mk_congr rfl)))

/-- Two copies of `H - A` joined by two arcs are `-(q + 2 + q⁻¹)` times one of them less
`q² + 2q + 2 + 2q⁻¹ + q⁻²` times the arcs that join the legs of each with each other: the
source's relation of two tetravalent vertices, in its `q = v ^ 2`. -/
theorem tetravalent_bigon
    (hf : face K [single, single] [single, single] (crossWeb K) (crossWeb K)
        (layer K [] (.cap single) []) ∈
      webSpan K (S := signature) [] [single, single, single, single])
    (hx : crossWeb K ∈ webSpan K (S := signature) [] [single, single, single, single])
    (ha : layerProd K aLayers ∈ webSpan K (S := signature) [] [single, single, single, single]) :
    (PlanarWebCategory.homMk (face K [single, single] [single, single] (crossWeb K) (crossWeb K)
        (layer K [] (.cap single) [])) hf :
          (⟨[]⟩ : Spider v) ⟶ ⟨[single, single, single, single]⟩) =
      (-(((v ^ (2 : ℤ) : Kˣ) : K) + 2 + ((v ^ (-2 : ℤ) : Kˣ) : K))) •
          PlanarWebCategory.homMk (crossWeb K) hx -
        (((v ^ (4 : ℤ) : Kˣ) : K) + 2 * ((v ^ (2 : ℤ) : Kˣ) : K) + 2 +
            2 * ((v ^ (-2 : ℤ) : Kˣ) : K) + ((v ^ (-4 : ℤ) : Kˣ) : K)) •
          PlanarWebCategory.homMk (layerProd K aLayers) ha := by
  refine (((crossWeb_bigon v).trans (PlanarWebCategory.DiagEq.of_eq
    (crossWeb_bigon v).mem_right ?_)).mk_eq).trans
      ((Hom₂.mk_add (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ ha)).trans
        ((congrArg₂ (· + ·) (Hom₂.mk_smul _ hx) (Hom₂.mk_smul _ ha)).trans
          (by rw [sub_eq_add_neg, ← neg_smul]; rfl)))
  rw [sub_eq_add_neg, ← neg_smul, qInt_two_sq, loopValue]
  ring_nf

/-- A state sum in which isotopy and the relations imposed in the spider hold gives a circle of
either kind and a theta web, drawn as a bigon closed by an arc, the values `-[2][6]/[3]`,
`[5][6]/([2][3])` and `-[2]² [5][6]/([2][3])`. -/
theorem stateSum_closed {Λ : Type} (M : StrandModel K Piece.dom (Piece.cod (S := signature)) Λ)
    (hM : ∀ x y, ∀ ρ ∈ signature.isotopyRelations K x y ∪ Spider.imposed v x y,
      ∀ s ∈ M.states x, stateOp M.loc ρ (Finsupp.single s 1) = 0) :
    stateOp M.loc (layer K [] (.cup single) [] * layer K [] (.cap single) [])
        (Finsupp.single [] 1) =
      Finsupp.single [] (-(((v ^ (4 : ℤ) : Kˣ) : K) + ((v ^ (2 : ℤ) : Kˣ) : K) +
        ((v ^ (-2 : ℤ) : Kˣ) : K) + ((v ^ (-4 : ℤ) : Kˣ) : K))) ∧
    stateOp M.loc (layer K [] (.cup double) [] * layer K [] (.cap double) [])
        (Finsupp.single [] 1) =
      Finsupp.single [] (((v ^ (6 : ℤ) : Kˣ) : K) + ((v ^ (2 : ℤ) : Kˣ) : K) + 1 +
        ((v ^ (-2 : ℤ) : Kˣ) : K) + ((v ^ (-6 : ℤ) : Kˣ) : K)) ∧
    stateOp M.loc (layer (S := signature) K [] (.cup double) [] *
        whisk K [] [double] (layerProd K bigonLayers) * layer K [] (.cap double) [])
        (Finsupp.single [] 1) =
      Finsupp.single [] (-qInt v 2 ^ 2 * (((v ^ (6 : ℤ) : Kˣ) : K) + ((v ^ (2 : ℤ) : Kˣ) : K) + 1 +
        ((v ^ (-2 : ℤ) : Kˣ) : K) + ((v ^ (-6 : ℤ) : Kˣ) : K))) := by
  have value : ∀ {m : signature.Diagram K} {c : K},
      PlanarWebCategory.DiagEq (relations v) [] [] m (c • 1) →
        stateOp M.loc m (Finsupp.single [] 1) = Finsupp.single [] c := by
    intro m c h
    have := PlanarWebCategory.stateOp_eq_of_homMk_eq M (fun x y ρ hρ _ s hs => hM x y ρ hρ s hs)
      (s := (⟨[]⟩ : Spider v)) (t := ⟨[]⟩) h.mk_eq (σ := []) List.Forall₂.nil
    simpa [stateOp_one] using this
  have hw : ∀ c : Strand, layer K [] (.cup c) [] * layer K [] (.cap c) [] ∈
      webSpan K (S := signature) [] [] := fun c => by
    simpa [layerProd, layer] using prod_mem_cells (k := K)
      (show signature.IsWeb [] [] [([], .cup c, []), ([], .cap c, [])] by repeat' constructor)
  have one : ∀ c : K, c • 1 ∈ webSpan K (S := signature) [] [] := fun c =>
    Submodule.smul_mem _ c (one_mem_cells () [])
  have hd : PlanarWebCategory.DiagEq (relations v) [] []
      (layer K [] (.cup double) [] * layer K [] (.cap double) []) ((((v ^ (6 : ℤ) : Kˣ) : K) +
        ((v ^ (2 : ℤ) : Kˣ) : K) + 1 + ((v ^ (-2 : ℤ) : Kˣ) : K) + ((v ^ (-6 : ℤ) : Kˣ) : K)) • 1) :=
    PlanarWebCategory.diagEq_of_rel Relation.doubleLoop (hw double) (one _)
  refine ⟨value (PlanarWebCategory.diagEq_of_rel ?_ (hw single) (one _)), value hd, value ?_⟩
  · rw [neg_smul, sub_neg_eq_add]
    exact Relation.singleLoop
  · have hb : PlanarWebCategory.DiagEq (relations v) [double] [double] (layerProd K bigonLayers)
        ((-qInt v 2 ^ 2) • 1) :=
      PlanarWebCategory.diagEq_of_rel (by rw [neg_smul, sub_neg_eq_add]; exact Relation.bigon)
        (prod_mem_cells (show signature.IsWeb [double] [double] bigonLayers by repeat' constructor))
        (Submodule.smul_mem _ _ (one_mem_cells () _))
    have hc : layer (S := signature) K [] (.cup double) [] ∈
        webSpan K (S := signature) [] [double, double] := by
      simpa [layerProd, layer] using prod_mem_cells (k := K)
        (show signature.IsWeb [] [double, double] [([], .cup double, [])] by repeat' constructor)
    have hk : layer (S := signature) K [] (.cap double) [] ∈
        webSpan K (S := signature) [double, double] [] := by
      simpa [layerProd, layer] using prod_mem_cells (k := K)
        (show signature.IsWeb [double, double] [] [([], .cap double, [])] by repeat' constructor)
    have := ((PlanarWebCategory.DiagEq.refl (rel := relations v) hc).mul
      (hb.whisk [] [double])).mul (.refl hk)
    refine this.trans ?_
    have e := hd.smul (-qInt v 2 ^ 2)
    simpa [smul_smul] using e

/-- The relations on the empty boundary are the two loops with the source's values, written in
its `q = v ^ 2`. -/
theorem relations_loops :
    relations v [] [] =
      {layer K [] (.cup single) [] * layer K [] (.cap single) [] +
          ((((v ^ 2) ^ (2 : ℤ) : Kˣ) : K) + ((v ^ 2 : Kˣ) : K) + (((v ^ 2)⁻¹ : Kˣ) : K) +
            (((v ^ 2) ^ (-2 : ℤ) : Kˣ) : K)) • 1,
        layer K [] (.cup double) [] * layer K [] (.cap double) [] -
          ((((v ^ 2) ^ (3 : ℤ) : Kˣ) : K) + ((v ^ 2 : Kˣ) : K) + 1 + (((v ^ 2)⁻¹ : Kˣ) : K) +
            (((v ^ 2) ^ (-3 : ℤ) : Kˣ) : K)) • 1} := by
  have hq : ∀ n : ℤ, (v ^ 2) ^ n = v ^ (2 * n) := fun n => by
    rw [zpow_mul]
    rfl
  have h₁ : v ^ (2 : ℤ) = v ^ 2 := zpow_natCast v 2
  have h₂ : v ^ (-2 : ℤ) = (v ^ 2)⁻¹ := by rw [zpow_neg, h₁]
  rw [hq 2, hq (-2), hq 3, hq (-3), ← h₁, show (v ^ (2 : ℤ))⁻¹ = v ^ (-2 : ℤ) from
    (zpow_neg v 2).symm]
  ext m
  constructor
  · intro h
    cases h with
    | singleLoop => exact Or.inl rfl
    | doubleLoop => exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Relation.singleLoop
    · exact Relation.doubleLoop

/-- The only relation on one double leg is the lollipop. -/
theorem relations_lollipop : relations v [] [double] = {layerProd K lollipopLayers} := by
  ext m
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Relation.lollipop

/-- The only relation on a double strand makes a bigon `-(q + 2 + q⁻¹)` times the strand. -/
theorem relations_bigon :
    relations v [double] [double] =
      {layerProd K bigonLayers +
        (((v ^ 2 : Kˣ) : K) + 2 + (((v ^ 2)⁻¹ : Kˣ) : K)) • 1} := by
  have e : ((v ^ 2 : Kˣ) : K) + 2 + (((v ^ 2)⁻¹ : Kˣ) : K) = qInt v 2 ^ 2 := by
    simp [qInt_two_sq, zpow_neg]
  rw [e]
  ext m
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Relation.bigon

/-- The only relation on three double legs is the empty triangle. -/
theorem relations_triangle :
    relations v [] [double, double, double] = {layerProd K triangleLayers} := by
  ext m
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Relation.triangle

/-- The only relation on four single legs is the flip. -/
theorem relations_flip :
    relations v [] [single, single, single, single] =
      {rotated K (layerProd K hLayers - layerProd K aLayers) -
        (layerProd K hLayers - layerProd K aLayers)} := by
  ext m
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Relation.flip

/-- There is no relation at any other boundary: nothing reduces a single strand, two strands or
an arc, and no relation has its legs at the bottom only. -/
theorem relations_empty :
    relations v [single] [single] = ∅ ∧ relations v [single, single] [single, single] = ∅ ∧
      relations v [] [single, single] = ∅ ∧ relations v [double] [] = ∅ ∧
      relations v [single, single, single, single] [] = ∅ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine Set.eq_empty_of_forall_notMem fun m h => ?_ <;> cases h

/-- The relations depend on the square root `v` of the source's `q` through `q` alone. -/
theorem relations_eq_of_sq_eq {w : Kˣ} (h : v ^ 2 = w ^ 2) : relations v = relations w := by
  have key : ∀ a b : Kˣ, a ^ 2 = b ^ 2 → ∀ {s t : List signature.Colour}
      {m : signature.Diagram K}, Relation a s t m → Relation b s t m := by
    intro a b h s t m hm
    have e : ∀ n : ℤ, a ^ (2 * n) = b ^ (2 * n) := fun n => by
      rw [zpow_mul, zpow_mul, zpow_ofNat, zpow_ofNat, h]
    have e₁ : a ^ (2 : ℤ) = b ^ (2 : ℤ) := by simpa using e 1
    have e₂ : a ^ (4 : ℤ) = b ^ (4 : ℤ) := by simpa using e 2
    have e₃ : a ^ (6 : ℤ) = b ^ (6 : ℤ) := by simpa using e 3
    have e₁' : a ^ (-2 : ℤ) = b ^ (-2 : ℤ) := by simpa using e (-1)
    have e₂' : a ^ (-4 : ℤ) = b ^ (-4 : ℤ) := by simpa using e (-2)
    have e₃' : a ^ (-6 : ℤ) = b ^ (-6 : ℤ) := by simpa using e (-3)
    cases hm with
    | singleLoop => rw [e₁, e₂, e₁', e₂']; exact Relation.singleLoop
    | doubleLoop => rw [e₁, e₃, e₁', e₃']; exact Relation.doubleLoop
    | lollipop => exact Relation.lollipop
    | bigon =>
      have eb : qInt a 2 ^ 2 = qInt b 2 ^ 2 := by rw [qInt_two_sq, qInt_two_sq, e₁, e₁']
      rw [eb]
      exact Relation.bigon
    | triangle => exact Relation.triangle
    | flip => exact Relation.flip
  funext s t
  ext m
  exact ⟨fun hm => key v w h hm, fun hm => key w v h.symm hm⟩

/-- Two tetravalent vertices joined by two arcs, the layers spelled out: `-(q + 2 + q⁻¹)` times a
tetravalent vertex less `q² + 2q + 2 + 2q⁻¹ + q⁻²` times two arcs, in the source's `q = v ^ 2`. -/
theorem tetravalent_bigon_layers :
    ∃ hl hr,
      (PlanarWebCategory.homMk
          (crossWeb K * whisk K [single, single, single, single] [] (crossWeb K) *
            layer (S := signature) K [single, single, single] (.cap single)
              [single, single, single] *
            layer (S := signature) K [single, single] (.cap single) [single, single]) hl :
            (⟨[]⟩ : Spider v) ⟶ ⟨[single, single, single, single]⟩) =
        PlanarWebCategory.homMk
          ((-(((v ^ (2 : ℤ) : Kˣ) : K) + 2 + ((v ^ (-2 : ℤ) : Kˣ) : K))) • crossWeb K -
            (((v ^ (4 : ℤ) : Kˣ) : K) + 2 * ((v ^ (2 : ℤ) : Kˣ) : K) + 2 +
              2 * ((v ^ (-2 : ℤ) : Kˣ) : K) + ((v ^ (-4 : ℤ) : Kˣ) : K)) • layerProd K aLayers)
          hr := by
  have hc : ((v ^ (2 : ℤ) : Kˣ) : K) + 2 + ((v ^ (-2 : ℤ) : Kˣ) : K) + loopValue v =
      ((v ^ (4 : ℤ) : Kˣ) : K) + 2 * ((v ^ (2 : ℤ) : Kˣ) : K) + 2 +
        2 * ((v ^ (-2 : ℤ) : Kˣ) : K) + ((v ^ (-4 : ℤ) : Kˣ) : K) := by
    rw [loopValue]
    ring
  have h := crossWeb_bigon v
  have el : face K [single, single] [single, single] (crossWeb K) (crossWeb K)
      (layer K [] (.cap single) []) =
      crossWeb K * whisk K [single, single, single, single] [] (crossWeb K) *
        layer (S := signature) K [single, single, single] (.cap single) [single, single, single] *
        layer (S := signature) K [single, single] (.cap single) [single, single] := by
    simp [face, layer, map_mul, whisk_whisk, mul_assoc]
  have h' := (PlanarWebCategory.DiagEq.of_eq (rel := relations v) (el ▸ h.mem_left) el.symm).trans h
  rw [qInt_two_sq, hc] at h'
  exact ⟨h'.mem_left, h'.mem_right, h'.mk_eq⟩

/-- The source's relation of a triangle of three tetravalent vertices: `q + 2 + q⁻¹` times the
sum of the three pictures of a tetravalent vertex beside an arc plus
`q² + 4q + 6 + 4q⁻¹ + q⁻²` times three arcs, in its `q = v ^ 2`. -/
theorem tetravalent_triangle :
    ∃ hl hr,
      (PlanarWebCategory.homMk
          (crossWeb K * whisk K [single, single, single, single] [] (crossWeb K) *
            layer (S := signature) K [single, single, single] (.cap single)
              [single, single, single] *
            whisk K [single, single, single] [single, single, single] (crossWeb K) *
            layer (S := signature) K [single, single] (.cap single)
              [single, single, single, single, single, single] *
            layer (S := signature) K [single, single, single, single] (.cap single)
              [single, single]) hl :
            (⟨[]⟩ : Spider v) ⟶ ⟨[single, single, single, single, single, single]⟩) =
        PlanarWebCategory.homMk
          ((((v ^ (2 : ℤ) : Kˣ) : K) + 2 + ((v ^ (-2 : ℤ) : Kˣ) : K)) •
              (crossWeb K *
                  layer (S := signature) K [] (.cup single) [single, single, single, single] +
                crossWeb K *
                  layer (S := signature) K [single, single] (.cup single) [single, single] +
                crossWeb K *
                  layer (S := signature) K [single, single, single, single] (.cup single) []) +
            (((v ^ (4 : ℤ) : Kˣ) : K) + 4 * ((v ^ (2 : ℤ) : Kˣ) : K) + 6 +
                4 * ((v ^ (-2 : ℤ) : Kˣ) : K) + ((v ^ (-4 : ℤ) : Kˣ) : K)) •
              (layerProd K aLayers *
                layer (S := signature) K [single, single, single, single] (.cup single) [])) hr := by
  have hc : 3 * (((v ^ (2 : ℤ) : Kˣ) : K) + 2 + ((v ^ (-2 : ℤ) : Kˣ) : K)) + loopValue v =
      ((v ^ (4 : ℤ) : Kˣ) : K) + 4 * ((v ^ (2 : ℤ) : Kˣ) : K) + 6 +
        4 * ((v ^ (-2 : ℤ) : Kˣ) : K) + ((v ^ (-4 : ℤ) : Kˣ) : K) := by
    rw [loopValue]
    ring
  have h := crossWeb_triangle v
  have el : face K [single, single] [single, single] (crossWeb K) (crossWeb K)
      (side K [single, single] (crossWeb K)) =
      crossWeb K * whisk K [single, single, single, single] [] (crossWeb K) *
        layer (S := signature) K [single, single, single] (.cap single) [single, single, single] *
        whisk K [single, single, single] [single, single, single] (crossWeb K) *
        layer (S := signature) K [single, single] (.cap single)
          [single, single, single, single, single, single] *
        layer (S := signature) K [single, single, single, single] (.cap single)
          [single, single] := by
    simp [face, side, layer, map_mul, whisk_whisk, mul_assoc]
  have h' := (PlanarWebCategory.DiagEq.of_eq (rel := relations v) (el ▸ h.mem_left) el.symm).trans h
  rw [qInt_two_sq, hc] at h'
  exact ⟨h'.mem_left, h'.mem_right, h'.mk_eq⟩

/-- At `q = 1` the two pairings of four neighbouring legs differ: `A` is not invariant under
rotation. -/
theorem pairing_not_rotation_invariant
    (hr : rotated ℤ (layerProd ℤ aLayers) ∈
      webSpan ℤ (S := signature) [] [single, single, single, single])
    (ha : layerProd ℤ aLayers ∈ webSpan ℤ (S := signature) [] [single, single, single, single]) :
    (PlanarWebCategory.homMk (rotated ℤ (layerProd ℤ aLayers)) hr :
        (⟨[]⟩ : Spider (1 : ℤˣ)) ⟶ ⟨[single, single, single, single]⟩) ≠
      PlanarWebCategory.homMk (layerProd ℤ aLayers) ha := by
  intro h
  have e := DFunLike.congr_fun (PlanarWebCategory.stateOp_eq_of_homMk_eq classicalModel
    (fun _ _ _ hρ _ _ hs => classical_vanishes hρ hs) h (σ := ([] : List (Fin 5)))
    List.Forall₂.nil) [0, 3, 1, 2]
  rw [rotated, layer, layer,
    show FreeAlgebra.ι ℤ (([] : List signature.Colour), (.cup single : signature.Piece),
        ([] : List signature.Colour)) * whisk ℤ [single] [single] (layerProd ℤ aLayers) *
        FreeAlgebra.ι ℤ (([] : List signature.Colour), (.cap single : signature.Piece),
          [single, single, single, single]) =
      layerProd ℤ (([], .cup single, []) :: (whiskLayers [single] [single] aLayers ++
        [([], .cap single, [single, single, single, single])])) by
      simp [layerProd, aLayers, whiskLayers, mul_assoc],
    layerProd, layerProd, show classicalModel.loc = StateSum.locOf classicalValue from rfl,
    StateSum.stateOp_prod, StateSum.stateOp_prod, StateSum.toFinsupp_apply,
    StateSum.toFinsupp_apply] at e
  revert e
  decide

/-- At `q = 1` the web `H` alone is not invariant under rotation. -/
theorem h_not_rotation_invariant
    (hr : rotated ℤ (layerProd ℤ hLayers) ∈
      webSpan ℤ (S := signature) [] [single, single, single, single])
    (hh : layerProd ℤ hLayers ∈ webSpan ℤ (S := signature) [] [single, single, single, single])
    (hra : rotated ℤ (layerProd ℤ aLayers) ∈
      webSpan ℤ (S := signature) [] [single, single, single, single])
    (ha : layerProd ℤ aLayers ∈ webSpan ℤ (S := signature) [] [single, single, single, single]) :
    (PlanarWebCategory.homMk (rotated ℤ (layerProd ℤ hLayers)) hr :
        (⟨[]⟩ : Spider (1 : ℤˣ)) ⟶ ⟨[single, single, single, single]⟩) ≠
      PlanarWebCategory.homMk (layerProd ℤ hLayers) hh := by
  intro h
  have hm : rotated ℤ (layerProd ℤ hLayers - layerProd ℤ aLayers) ∈
      webSpan ℤ (S := signature) [] [single, single, single, single] := by
    simpa [rotated, mul_sub, sub_mul] using Submodule.sub_mem _ hr hra
  have f := flip_value (1 : ℤˣ) hm (Submodule.sub_mem _ hh ha)
  apply pairing_not_rotation_invariant hra ha
  unfold PlanarWebCategory.homMk at h f ⊢
  rw [Hom₂.mk_eq_mk_iff] at h f ⊢
  have := Submodule.sub_mem _ h f
  convert this using 1
  simp only [rotated, map_sub, mul_sub, sub_mul]
  abel

end Skein.B2.Sanity
