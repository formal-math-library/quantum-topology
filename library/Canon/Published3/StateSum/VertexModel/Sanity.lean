/-
Tests for vertex models on link diagrams.
-/
import Canon.Published3.StateSum.VertexModel
import Canon.Diagram.Circle.Sanity
import Canon.Diagram.Component.Sanity
import Canon.LinkPoly.KauffmanBracket

/-!
# Tests for vertex models on link diagrams

The number of labellings, the labellings that are constant on the components, a link without
crossings, and the Kauffman bracket as a vertex model.
-/

namespace Published3.VertexModelSanity

open Diagram Diagram.PD Finset

variable {R : Type*} [CommSemiring R] (D : PD)

/-- In the diagram with one crossing one edge, with the label `a`, joins the darts `0` and `1`, the
other one, with the label `b`, the darts `2` and `3`. -/
theorem stateWeight_kink {S : Type*} (W : (ZMod 4 → S) → R) (w : S → R)
    (ℓ : Example.kink.Edge → S) {a b : S} (ha : ℓ (Example.kink.edgeOf ((0 : Fin 1), 0)) = a)
    (hb : ℓ (Example.kink.edgeOf ((0 : Fin 1), 2)) = b) :
    vertexStateWeight Example.kink (S := fun _ => S) (fun _ => W) (fun _ => w) ℓ =
      W (fun i => if i = 0 ∨ i = 1 then a else b) * (w a * w b) := by
  subst ha hb
  have hu : (univ : Finset Example.kink.Edge) =
      {Example.kink.edgeOf ((0 : Fin 1), 0), Example.kink.edgeOf ((0 : Fin 1), 2)} := by decide
  rw [vertexStateWeight, hu, prod_pair (by decide)]
  refine congrArg (· * _) ((Fin.prod_univ_one _).trans (congrArg W (funext fun i => ?_)))
  fin_cases i
  · rfl
  · exact congrArg ℓ (by decide)
  · rfl
  · exact congrArg ℓ (by decide)

/-- When all weights are one, the state sum is the number of labellings. -/
theorem stateSum_one {S : D.Edge → Type*} [∀ e, Fintype (S e)] :
    vertexStateSum D (S := S) (fun _ _ => (1 : ℕ)) (fun _ _ => 1) = ∏ e, Fintype.card (S e) := by
  simp [vertexStateSum, vertexStateWeight, Fintype.card_pi]

/-- When the crossings have the weight one, every edge contributes the sum of the weights of its
labels. -/
theorem stateSum_of_crossing_one {S : D.Edge → Type*} [∀ e, Fintype (S e)] (w : ∀ e, S e → R) :
    vertexStateSum D (fun _ _ => 1) w = ∏ e, ∑ a, w e a := by
  simp only [vertexStateSum, vertexStateWeight, prod_const_one, one_mul]
  rw [prod_univ_sum, Fintype.piFinset_univ]

/-- A round circle contributes the trace of the diagonal matrix of its edge weights. -/
theorem stateSum_unlink {S : Type*} [Fintype S] (k : ℕ) (w : S → R) :
    vertexStateSum (Example.unlink k) (S := fun _ => S) (fun _ _ => 1) (fun _ => w) =
      (∑ a, w a) ^ k := by
  rw [stateSum_of_crossing_one, prod_const, card_univ, CircleSanity.card_edge]
  exact congrArg _ (Nat.zero_add k)

/-- The labellings that are constant on the fibres of a surjective map from the edges to `C` number
`|S| ^ |C|`. -/
theorem card_labellings {C S : Type*} [Fintype C] [Fintype S] [DecidableEq S] {f : D.Edge → C}
    (hf : Function.Surjective f) (P : (D.Edge → S) → Prop) [DecidablePred P]
    (hP : ∀ ℓ, P ℓ ↔ ∀ e e', f e = f e' → ℓ e = ℓ e') :
    (univ.filter P).card = Fintype.card S ^ Fintype.card C := by
  classical
  have h : univ.filter P = univ.image fun g : C → S => g ∘ f := by
    ext ℓ
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hℓ
      refine ⟨fun x => ℓ (Function.surjInv hf x), funext fun e => ?_⟩
      exact (hP ℓ).1 hℓ _ _ (Function.surjInv_eq hf (f e))
    · rintro ⟨g, rfl⟩
      exact (hP _).2 fun e e' he => congrArg g he
  rw [h, card_image_of_injective _ hf.injective_comp_right, card_univ, Fintype.card_fun]

/-- The labellings of the edges by `S` that are constant on the components of the link number
`|S| ^ n`, where `n` is the number of components. -/
theorem stateSum_component (S : Type) [Fintype S] [DecidableEq S] :
    vertexStateSum D (S := fun _ => S) (fun _ a => if a 0 = a 2 ∧ a 1 = a 3 then 1 else 0)
      (fun _ _ => 1) = Fintype.card S ^ D.numComponentsB := by
  obtain ⟨f, hf, hl, hs⟩ := CircleSanity.exists_component_of_edge D
  rw [← ComponentSanity.card_component D, ← card_labellings D hs
    (fun ℓ : D.Edge → S => ∀ c ∈ univ, ℓ (D.edgeOf (c, 0)) = ℓ (D.edgeOf (c, 2)) ∧
      ℓ (D.edgeOf (c, 1)) = ℓ (D.edgeOf (c, 3)))]
  · simp only [vertexStateSum, vertexStateWeight, prod_const_one, mul_one]
    rw [card_filter]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [prod_ite_zero, prod_const_one]
    split_ifs <;> rfl
  · intro ℓ
    constructor
    · intro h e e' he
      have hopp : ∀ d, ℓ (D.edgeOf (D.opp d)) = ℓ (D.edgeOf d) := by
        rintro ⟨c, i⟩
        obtain ⟨h1, h2⟩ := h c (mem_univ c)
        fin_cases i
        exacts [h1.symm, h2.symm, h1, h2]
      rcases CircleSanity.edge_eq_edgeOf_or_eq_inr D e with ⟨d, rfl⟩ | ⟨l, rfl⟩ <;>
        rcases CircleSanity.edge_eq_edgeOf_or_eq_inr D e' with ⟨d', rfl⟩ | ⟨l', rfl⟩
      · rw [hf, hf] at he
        exact ComponentSanity.eq_of_componentOf_eq D (fun d => ℓ (D.edgeOf d))
          (fun d => congrArg ℓ (CircleSanity.edgeOf_edge D d)) hopp he
      · rw [hf, hl] at he
        exact absurd he (ComponentSanity.componentOf_ne_loopComponent D d l')
      · rw [hf, hl] at he
        exact absurd he.symm (ComponentSanity.componentOf_ne_loopComponent D d' l)
      · rw [hl, hl] at he
        rw [ComponentSanity.loopComponent_injective D he]
    · intro h c _
      refine ⟨h _ _ ?_, h _ _ ?_⟩ <;> rw [hf, hf]
      · exact (ComponentSanity.componentOf_opp D (c, 0)).symm
      · exact (ComponentSanity.componentOf_opp D (c, 1)).symm

/-- The labels at the ends of strands of a crossing agree along the smoothing arcs of a state. -/
def AgreesAt {S : Type*} (s : D.State) (ℓ : D.Edge → S) (c : D.Crossing) : Prop :=
  ∀ i, ℓ (D.edgeOf (D.smooth s (c, i))) = ℓ (D.edgeOf (c, i))

instance {S : Type*} [DecidableEq S] (s : D.State) (ℓ : D.Edge → S) (c : D.Crossing) :
    Decidable (AgreesAt D s ℓ c) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- The labellings that are constant on the circles of a state `s` number `|S| ^ n`, where `n` is
the number of circles. -/
theorem card_agreesAt (S : Type*) [Fintype S] [DecidableEq S] (s : D.State) :
    (univ.filter fun ℓ : D.Edge → S => ∀ c, AgreesAt D s ℓ c).card =
      Fintype.card S ^ D.numCircles s := by
  rw [← CircleSanity.card_circle, card_labellings D (D.circleOf_surjective s)]
  intro ℓ
  constructor
  · intro h e e' he
    rcases CircleSanity.edge_eq_edgeOf_or_eq_inr D e with ⟨d, rfl⟩ | ⟨l, rfl⟩ <;>
      rcases CircleSanity.edge_eq_edgeOf_or_eq_inr D e' with ⟨d', rfl⟩ | ⟨l', rfl⟩
    · exact CircleSanity.eq_of_dartCircle_eq D s (fun d => ℓ (D.edgeOf d))
        (fun d => congrArg ℓ (CircleSanity.edgeOf_edge D d)) (fun d => h d.1 d.2) he
    · exact absurd he (D.dartCircle_ne_loopCircle s d l')
    · exact absurd he.symm (D.dartCircle_ne_loopCircle s d' l)
    · rw [D.loopCircle_injective s he]
  · intro h c i
    exact h _ _ (D.dartCircle_smooth s (c, i))

/-- The Kauffman bracket as a vertex model: the labels are the elements of a set `S` whose number
of elements is the value `-A² - A⁻²` of a loop, and a crossing has the weight `A` for labels that
agree along its `A`-smoothing plus the weight `A⁻¹` for labels that agree along its
`B`-smoothing. -/
theorem stateSum_kauffman {R : Type*} [CommRing R] (A : Rˣ) {S : Type*} [Fintype S]
    [DecidableEq S] (hS : (Fintype.card S : R) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) :
    vertexStateSum D (S := fun _ => S)
      (fun c a =>
        (if ∀ i, a (D.smooth (fun _ => false) (c, i)).2 = a i then (A : R) else 0) +
          if ∀ i, a (D.smooth (fun _ => true) (c, i)).2 = a i then ((A⁻¹ : Rˣ) : R) else 0)
      (fun _ _ => 1) = LinkPoly.bracketAt A D := by
  have hsm : ∀ (s : D.State) (c : D.Crossing) (i : ZMod 4),
      D.smooth s (c, i) = (c, (D.smooth (fun _ => s c) (c, i)).2) := by
    intro s c i
    unfold smooth
    split_ifs <;> rfl
  have hprod : ∀ s : D.State, ∏ c, (if s c = true then ((A⁻¹ : Rˣ) : R) else (A : R)) =
      (A : R) ^ (univ.filter fun c => s c = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (univ.filter fun c => s c = true).card := by
    intro s
    rw [prod_ite, prod_const, prod_const, mul_comm]
    simp
  let F : D.Crossing → Bool → (D.Edge → S) → R := fun c b ℓ =>
    if ∀ i, ℓ (D.edgeOf (c, (D.smooth (fun _ => b) (c, i)).2)) = ℓ (D.edgeOf (c, i)) then
      (if b = true then ((A⁻¹ : Rˣ) : R) else (A : R)) else 0
  have h1 : ∀ ℓ : D.Edge → S, ∏ c, (F c false ℓ + F c true ℓ) =
      ∑ s : D.State, ∏ c, F c (s c) ℓ := by
    intro ℓ
    have h := prod_univ_sum (fun _ : D.Crossing => (univ : Finset Bool)) fun c b => F c b ℓ
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    exact prod_congr rfl fun c _ => by rw [Fintype.sum_bool, add_comm]
  have h2 : ∀ (s : D.State) (ℓ : D.Edge → S), ∏ c, F c (s c) ℓ =
      if ∀ c, AgreesAt D s ℓ c then
        ∏ c, (if s c = true then ((A⁻¹ : Rˣ) : R) else (A : R)) else 0 := by
    intro s ℓ
    have h : ∀ c, F c (s c) ℓ = if AgreesAt D s ℓ c then
        (if s c = true then ((A⁻¹ : Rˣ) : R) else (A : R)) else 0 := by
      intro c
      refine if_congr (forall_congr' fun i => ?_) rfl rfl
      rw [hsm s]
    rw [prod_congr rfl fun c _ => h c, prod_ite_zero]
    simp
  simp only [vertexStateSum, vertexStateWeight, prod_const_one, mul_one]
  refine (sum_congr rfl fun ℓ _ => h1 ℓ).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_congr rfl fun ℓ _ => h2 s ℓ, ← sum_filter, sum_const, card_agreesAt, nsmul_eq_mul,
    Nat.cast_pow, hS, hprod, mul_comm]

end Published3.VertexModelSanity
