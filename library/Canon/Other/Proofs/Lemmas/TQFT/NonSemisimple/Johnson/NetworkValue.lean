import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.BlowUpSubstitution
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.MiddleLinear
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereUnknot
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Diagram

/-!
# Networks of Kirby coloured circles

A spine and its mirror are two coloured graphs side by side, joined by circles of Kirby colour,
one round each pair of an edge and its mirror. If a circle round such a pair evaluates to a
multiple of a maximum followed by a minimum, the circles pair the two graphs: the value is the
product of the multiples and of the two contractions, times the modified dimension of the last
edge that is left.

## Main definitions

* `Canon.UnrolledWeightModule.colourSum`: the evaluation of a diagram in combinations of colours.
* `Canon.UnrolledWeightModule.loopsClosure`: nested handles, each closed round a circle.
* `Canon.UnrolledWeightModule.network`: the closed network.

## Main results

* `Canon.UnrolledWeightModule.isExtendedRenormalizedValue_line`: the value at a line.
* `Canon.UnrolledWeightModule.colourSum_loopsClosure`
* `Canon.UnrolledWeightModule.isExtendedRenormalizedValue_network`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

open RenormalizedInvariant SlicedTangle Generator Skein ModifiedTraceConstruction

variable {r : ℕ} [r.AtLeastTwo]

/-- A diagram of strands and coupons coloured by weight modules. -/
abbrev WeightDiagram (s t : List (TangleEnd (UnrolledWeightModule r))) :=
  SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t

variable {m n : ℕ} {s t t' : List (TangleEnd (UnrolledWeightModule r))}

open scoped Classical in
/-- The evaluation of a diagram whose open colours are formal combinations, expanded linearly. -/
def colourSum (Ω : Fin m → UnrolledWeightModule r →₀ ℂ) (T : (Fin m → UnrolledWeightModule r) →
    WeightDiagram s t) :
    endsObject id s ⟶ endsObject id t :=
  ∑ c ∈ Fintype.piFinset fun i => (Ω i).support,
    (∏ i, Ω i (c i)) • (T c).eval id couponColour

/-- Scalars multiply in composites. -/
lemma smul_comp_smul (a b : ℂ) {X Y Z : (UnrolledWeightModule r)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (a • f) ≫ (b • g) = (a * b) • (f ≫ g) := by
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- Scalars pass strands on the left. -/
lemma padLeft_smul (l : List (TangleEnd (UnrolledWeightModule r))) (a : ℂ) (f : endsObject id s ⟶
    endsObject id t) :
    padLeft id l (a • f) = a • padLeft id l f := by
  simp only [padLeft, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

/-- Scalars pass strands on the right. -/
lemma padRight_smul (k : List (TangleEnd (UnrolledWeightModule r))) (a : ℂ) (f : endsObject id s ⟶
    endsObject id t) :
    padRight id (a • f) k = a • padRight id f k := by
  simp only [padRight, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- A diagram without open colours. -/
lemma colourSum_const (Ω : Fin 0 → UnrolledWeightModule r →₀ ℂ) (T : (Fin 0 →
    UnrolledWeightModule r) → WeightDiagram s t) :
    colourSum Ω T = (T Fin.elim0).eval id couponColour := by
  classical
  simp [colourSum, Fintype.piFinset_of_isEmpty, Subsingleton.elim _ (Fin.elim0 : Fin 0 →
    UnrolledWeightModule r)]

/-- A diagram with one open colour. -/
lemma colourSum_one (Ω : UnrolledWeightModule r →₀ ℂ) (T : (Fin 1 → UnrolledWeightModule r) →
    WeightDiagram s t) :
    colourSum (fun _ => Ω) T = Ω.sum fun U z => z • (T fun _ => U).eval id couponColour := by
  classical
  refine Finset.sum_bij' (fun c _ => c 0) (fun U _ _ => U) (fun c hc => Fintype.mem_piFinset.1 hc 0)
    (fun U hU => Fintype.mem_piFinset.2 fun _ => hU)
    (fun c _ => funext fun i => by simp [Fin.fin_one_eq_zero i]) (fun _ _ => rfl) fun c _ => ?_
  have e : c = fun _ => c 0 := funext fun i => by simp [Fin.fin_one_eq_zero i]
  conv_lhs => rw [e]
  simp

/-- Combinations compose. -/
theorem colourSum_comp (Ω : Fin m → UnrolledWeightModule r →₀ ℂ) (Ω' : Fin n →
    UnrolledWeightModule r →₀ ℂ)
    (S : (Fin m → UnrolledWeightModule r) → WeightDiagram s t)
    (T : (Fin n → UnrolledWeightModule r) → WeightDiagram t t') :
    colourSum (Fin.append Ω Ω')
        (fun c => (S (c ∘ Fin.castAdd n)).comp (T (c ∘ Fin.natAdd m))) =
      colourSum Ω S ≫ colourSum Ω' T := by
  classical
  simp only [colourSum, Preadditive.sum_comp, Preadditive.comp_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun c _ => (c ∘ Fin.natAdd m, c ∘ Fin.castAdd n))
    (fun p _ => Fin.append p.2 p.1) (fun c hc => ?_) (fun p hp => ?_)
    (fun c _ => Fin.append_castAdd_natAdd) (fun p _ => by simp [Function.comp_def]) fun c _ => ?_
  · rw [Fintype.mem_piFinset] at hc
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => ?_,
      Fintype.mem_piFinset.2 fun i => ?_⟩
    · simpa using hc (Fin.natAdd m i)
    · simpa using hc (Fin.castAdd n i)
  · obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
    rw [Fintype.mem_piFinset] at h₁ h₂
    refine Fintype.mem_piFinset.2 fun i => ?_
    induction i using Fin.addCases with
    | left i => simpa using h₂ i
    | right i => simpa using h₁ i
  · simp [eval_comp, Fin.prod_univ_add, smul_smul, mul_comm]

/-- Combinations pass to a diagram put above. -/
theorem colourSum_comp_right (Ω : Fin m → UnrolledWeightModule r →₀ ℂ) (S : (Fin m →
    UnrolledWeightModule r) → WeightDiagram s t)
    (d : WeightDiagram t t') :
    colourSum Ω (fun c => (S c).comp d) = colourSum Ω S ≫ d.eval id couponColour := by
  simp [colourSum, eval_comp, Preadditive.sum_comp]

/-- The first open colour split off a diagram in which it comes last. -/
theorem colourSum_succ (Ω : Fin (m + 1) → UnrolledWeightModule r →₀ ℂ) (S : (Fin m →
    UnrolledWeightModule r) → WeightDiagram s t)
    (T : (UnrolledWeightModule r) → WeightDiagram t t') :
    colourSum Ω (fun c => (S (c ∘ Fin.succ)).comp (T (c 0))) =
      colourSum (Ω ∘ Fin.succ) S ≫ colourSum (fun _ : Fin 1 => Ω 0) (fun c => T (c 0)) := by
  classical
  simp only [colourSum, Preadditive.sum_comp, Preadditive.comp_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun c _ => (fun _ : Fin 1 => c 0, fun i => c i.succ))
    (fun p _ => Fin.cons (p.1 0) p.2) (fun c hc => ?_) (fun p hp => ?_)
    (fun c _ => Fin.cons_self_tail c) (fun p _ => ?_) fun c _ => ?_
  · rw [Fintype.mem_piFinset] at hc
    exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun _ => hc 0,
      Fintype.mem_piFinset.2 fun i => hc i.succ⟩
  · obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
    rw [Fintype.mem_piFinset] at h₁ h₂
    exact Fintype.mem_piFinset.2 fun i => Fin.cases (h₁ 0) h₂ i
  · exact Prod.ext (funext fun i => by simp [Fin.fin_one_eq_zero i]) (funext fun i => by simp)
  · simp [eval_comp, Fin.prod_univ_succ, smul_smul, Function.comp_def]

/-- Combinations pass to diagrams with strands on the left. -/
theorem colourSum_whiskerLeft (l : List (TangleEnd (UnrolledWeightModule r))) (Ω : Fin m →
    UnrolledWeightModule r →₀ ℂ)
    (T : (Fin m → UnrolledWeightModule r) → WeightDiagram s t) :
    colourSum Ω (fun c => (T c).whiskerLeft l) = padLeft id l (colourSum Ω T) := by
  simp [colourSum, eval_whiskerLeft, padLeft, whiskerLeft_sum, Preadditive.sum_comp,
    Preadditive.comp_sum]

/-- Combinations pass to diagrams with strands on the right. -/
theorem colourSum_whiskerRight (Ω : Fin m → UnrolledWeightModule r →₀ ℂ) (T : (Fin m →
    UnrolledWeightModule r) → WeightDiagram s t)
    (k : List (TangleEnd (UnrolledWeightModule r))) :
    colourSum Ω (fun c => (T c).whiskerRight k) = padRight id (colourSum Ω T) k := by
  simp [colourSum, eval_whiskerRight, padRight, sum_whiskerRight, Preadditive.sum_comp,
    Preadditive.comp_sum]

/-- A combination that is a multiple of a composite stays one beside strands. -/
theorem colourSum_whisker_eq_smul (Ω : Fin m → UnrolledWeightModule r →₀ ℂ) (T : (Fin m →
    UnrolledWeightModule r) → WeightDiagram s t')
    (f : WeightDiagram s t) (g : WeightDiagram t t') {K : ℂ}
    (h : colourSum Ω T = K • (f.comp g).eval id couponColour) (l k : List (TangleEnd
      (UnrolledWeightModule r))) :
    colourSum Ω (fun c => ((T c).whiskerRight k).whiskerLeft l) =
      K • (((f.whiskerRight k).whiskerLeft l).eval id couponColour ≫
        ((g.whiskerRight k).whiskerLeft l).eval id couponColour) := by
  rw [colourSum_whiskerLeft, colourSum_whiskerRight, h, padRight_smul, padLeft_smul, eval_comp,
    padRight_comp, padLeft_comp]
  simp only [eval_whiskerLeft, eval_whiskerRight]

/-- A combination that is a multiple of a diagram, put between strands and followed by another
such, is the product of the multiples times their composite. -/
theorem colourSum_succ_eq_smul (Ω : Fin (m + 1) → UnrolledWeightModule r →₀ ℂ)
    (S : (Fin m → UnrolledWeightModule r) → WeightDiagram s t)
    (P : WeightDiagram s t) {a b : ℂ} (hS : colourSum (Ω ∘ Fin.succ) S = a • P.eval id couponColour)
    (l k : List (TangleEnd (UnrolledWeightModule r))) (T : (UnrolledWeightModule r) → WeightDiagram
      ((l ++ t) ++ k) t') (Q : WeightDiagram ((l ++ t) ++ k) t')
    (hT : colourSum (fun _ : Fin 1 => Ω 0) (fun c => T (c 0)) = b • Q.eval id couponColour) :
    colourSum Ω (fun c => (((S (c ∘ Fin.succ)).whiskerLeft l).whiskerRight k).comp (T (c 0))) =
      (b * a) • (((P.whiskerLeft l).whiskerRight k).comp Q).eval id couponColour := by
  rw [colourSum_succ Ω (fun c => ((S c).whiskerLeft l).whiskerRight k) T, hT,
    colourSum_whiskerRight, colourSum_whiskerLeft, hS, padLeft_smul, padRight_smul, smul_comp_smul,
    mul_comm b, eval_comp, eval_whiskerRight, eval_whiskerLeft]

/-- A line with a projective colour stands for an object of the ideal. -/
lemma endsObject_mem_ideal {e : TangleEnd (UnrolledWeightModule r)} (he : e ∈ s) (hP :
    Projective e.1) :
    rightIdealGeneratedBy (idealGenerator r) (endsObject id s) :=
  (isObjectIdeal_rightIdealGeneratedBy (C := (UnrolledWeightModule r))
    (idealGenerator r)).endsObject_mem
    ⟨e, he, generated_of_projective e.1⟩

/-- **The value at a line.** A closed graph split at a line with a projective colour has as value
in the combinations the trace, at that line, of the parts above and below. -/
theorem isExtendedRenormalizedValue_line {e : TangleEnd (UnrolledWeightModule r)} (he : e ∈ s)
    (hP : Projective e.1)
    (B : (Fin m → UnrolledWeightModule r) → WeightDiagram [] s) (A : (Fin n →
      UnrolledWeightModule r) → WeightDiagram s [])
    (Ωb : Fin m → UnrolledWeightModule r →₀ ℂ) (Ωa : Fin n → UnrolledWeightModule r →₀ ℂ) :
    IsExtendedRenormalizedValue
      (fun c => (B (c ∘ Fin.castAdd n)).comp (A (c ∘ Fin.natAdd m))) (Fin.append Ωb Ωa)
      (typicalTrace r _ (endsObject_mem_ideal he hP) (colourSum Ωa A ≫ colourSum Ωb B)) := by
  classical
  have hS := endsObject_mem_ideal he hP
  have hval : ∀ (p : WeightDiagram [] s) (q : WeightDiagram s []), IsProjectiveRenormalizedValue r
    (p.comp q)
      (typicalTrace r _ hS (q.eval id couponColour ≫ p.eval id couponColour)) := fun p q => by
    obtain ⟨x, hx⟩ := exists_isProjectiveRenormalizedValue (p.comp q) (by
      rcases IsPath.eq_or_exists_tgt p.isPath with h | ⟨y, hy, h⟩
      · exact absurd (h ▸ he) List.not_mem_nil
      · exact ⟨y, List.mem_append_left _ hy, e, List.mem_append_right _ (h ▸ he), hP⟩)
    have hx' := isLevelValue_unique isModifiedTrace_typicalTrace
      (isLevelValue_of_isProjectiveRenormalizedValue hx)
      ⟨_, p.slices, q.slices, p.isPath, q.isPath, hS, rfl,
        ⟨e, he, generated_of_projective e.1⟩,
        rfl⟩
    exact hx' ▸ hx
  refine ⟨fun c => typicalTrace r _ hS ((A (c ∘ Fin.natAdd m)).eval id couponColour ≫
    (B (c ∘ Fin.castAdd n)).eval id couponColour), fun c _ => hval _ _, ?_⟩
  simp only [colourSum, Preadditive.sum_comp, Preadditive.comp_sum, ← Finset.sum_product',
    map_sum]
  refine Finset.sum_bij' (fun p _ => Fin.append p.1 p.2)
    (fun c _ => (c ∘ Fin.castAdd n, c ∘ Fin.natAdd m)) (fun p hp => ?_) (fun c hc => ?_)
    (fun p _ => by simp [Function.comp_def]) (fun c _ => Fin.append_castAdd_natAdd) fun p _ => ?_
  · obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
    rw [Fintype.mem_piFinset] at h₁ h₂
    refine Fintype.mem_piFinset.2 fun i => ?_
    induction i using Fin.addCases with
    | left i => simpa using h₁ i
    | right i => simpa using h₂ i
  · rw [Fintype.mem_piFinset] at hc
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => ?_,
      Fintype.mem_piFinset.2 fun i => ?_⟩
    · simpa using hc (Fin.castAdd n i)
    · simpa using hc (Fin.natAdd m i)
  · rw [smul_comp_smul, map_smul, smul_eq_mul]
    simp [Fin.prod_univ_add, mul_comm, Function.comp_def]

/-- The trace of a maximum followed by a minimum on a typical edge and its mirror is the modified
dimension. -/
theorem typicalTrace_cap_comp_cup {α : ℂ} (hα : α ∈ typicalParameters r)
    (hS : rightIdealGeneratedBy (idealGenerator r) (endsObject id
      [(highestWeightModule r α, true), (highestWeightModule r α, false)])) :
    typicalTrace r _ hS
      ((ofGenerator (cap (highestWeightModule r α, true)) :
        WeightDiagram _ _).eval id couponColour ≫
        (ofGenerator (cup (highestWeightModule r α, true)) :
          WeightDiagram _ _).eval id couponColour) =
      modifiedDim r α :=
  haveI := projective_of_iso_typical hα (Iso.refl (highestWeightModule r α))
  (isLevelValue_unique isModifiedTrace_typicalTrace
    (isLevelValue_of_isProjectiveRenormalizedValue
      (RibbonGraphExamples.isProjectiveRenormalizedValue_circle hα Fin.elim0))
    ⟨_, [⟨[], cup (highestWeightModule r α, true), []⟩],
      [⟨[], cap (highestWeightModule r α, true), []⟩], ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hS, rfl,
      ⟨_, List.mem_cons_self, generated_of_projective (highestWeightModule r α)⟩, rfl⟩).symm

section Handles

variable (o : Bool)

/-- A maximum followed by a minimum on an edge and its mirror. -/
def capCup (L : UnrolledWeightModule r) : WeightDiagram [(L, true), (L, false)] [(L, true),
    (L, false)] :=
  (ofGenerator (cap (L, true))).comp (ofGenerator (cup (L, true)))

/-- The two maxima that close an edge and its mirror on themselves. -/
def capPair (L : UnrolledWeightModule r) : WeightDiagram [(L, false), (L, true), (L, false),
    (L, true)] [] :=
  ((ofGenerator (cap (L, false))).whiskerRight [(L, false), (L, true)]).comp
    (ofGenerator (cap (L, false)))

/-- A handle closed round a circle of colour `U`: an edge, met twice, and its mirror. -/
def loopClosure (L U : UnrolledWeightModule r) : WeightDiagram [(L, false), (L, true), (L, false),
    (L, true)] [] :=
  (((encircling o [(L, true), (L, false)] U).whiskerRight [(L, true)]).whiskerLeft
    [(L, false)]).comp (capPair L)

/-- The edge joined to its mirror at both ends. -/
def loopPairing (L : UnrolledWeightModule r) : WeightDiagram [(L, false), (L, true), (L, false),
    (L, true)] [] :=
  (((ofGenerator (cap (L, true))).whiskerRight [(L, true)]).whiskerLeft [(L, false)]).comp
    (ofGenerator (cap (L, false)))

/-- **One handle.** If the circle round an edge and its mirror evaluates to a multiple of a
maximum followed by a minimum, the handle closed round it joins the edge to its mirror. -/
theorem colourSum_loopClosure (L : UnrolledWeightModule r) (Ω : UnrolledWeightModule r →₀ ℂ) {K : ℂ}
    (hfus : Ω.sum (fun U z => z • (encircling o [(L, true), (L, false)] U :
      WeightDiagram _ _).eval id
      couponColour) = K • (capCup L).eval id couponColour) :
    colourSum (fun _ : Fin 1 => Ω) (fun c => loopClosure o L (c 0)) =
      K • (loopPairing L).eval id couponColour := by
  have snake : ((((capCup L).whiskerRight [(L, true)]).whiskerLeft [(L, false)]).comp
      (capPair L)).eval id couponColour = (loopPairing L).eval id couponColour :=
    eval_eq_of_equivalent (respectsCouponMoves id couponColour) (Relation.EqvGen.rel _ _
      ⟨[⟨[(L, false)], cap (L, true), [(L, true)]⟩], [⟨[], cap (L, false), []⟩], _, [],
        [],
        [(L, true)], .inl (.zigzagLeft (L, false)), by
          simp [capCup, capPair, SlicedTangle.comp, SlicedTangle.whiskerLeft,
            SlicedTangle.whiskerRight, ofGenerator, Slice.whisker, TangleEnd.flip], by
          simp [loopPairing, SlicedTangle.comp, SlicedTangle.whiskerLeft,
            SlicedTangle.whiskerRight, ofGenerator, Slice.whisker]⟩)
  rw [show (fun c : Fin 1 → (UnrolledWeightModule r) => loopClosure o L (c 0)) = fun c =>
      (((encircling o [(L, true), (L, false)] (c 0)).whiskerRight [(L, true)]).whiskerLeft
        [(L, false)]).comp (capPair L) from rfl,
    colourSum_comp_right, colourSum_whiskerLeft, colourSum_whiskerRight, colourSum_one, hfus,
    ← snake, eval_comp, eval_whiskerLeft, eval_whiskerRight, padRight_smul, padLeft_smul,
    Linear.smul_comp]

/-- The line below nested handles round a row `s`. -/
def loopRow (s : List (TangleEnd (UnrolledWeightModule r))) : List (UnrolledWeightModule r) → List
    (TangleEnd (UnrolledWeightModule r))
  | [] => s
  | L :: Ls => [(L, false), (L, true)] ++ loopRow s Ls ++ [(L, false), (L, true)]

/-- Nested handles, each closed round a circle, round a diagram `B` closing the row `s`. -/
def loopsClosure (B : WeightDiagram s []) :
    ∀ Ls : List (UnrolledWeightModule r), (Fin Ls.length → UnrolledWeightModule r) → WeightDiagram
      (loopRow s Ls) []
  | [], _ => B
  | L :: Ls, c =>
    (((loopsClosure B Ls (c ∘ Fin.succ)).whiskerLeft [(L, false), (L, true)]).whiskerRight
      [(L, false), (L, true)]).comp (loopClosure o L (c 0))

/-- Nested handles joined to their mirrors round `B`. -/
def loopsPairing (B : WeightDiagram s []) :
    ∀ Ls : List (UnrolledWeightModule r), WeightDiagram (loopRow s Ls) []
  | [] => B
  | L :: Ls =>
    (((loopsPairing B Ls).whiskerLeft [(L, false), (L, true)]).whiskerRight
      [(L, false), (L, true)]).comp (loopPairing L)

set_option maxRecDepth 8000 in
/-- **The handles pair the graphs.** -/
theorem colourSum_loopsClosure (B : WeightDiagram s []) : ∀ (Ls : List (UnrolledWeightModule r))
    (Ω : Fin Ls.length → UnrolledWeightModule r →₀ ℂ) (K : Fin Ls.length → ℂ),
    (∀ i, (Ω i).sum (fun U z => z • (encircling o [(Ls.get i, true), (Ls.get i, false)] U :
      WeightDiagram _ _).eval id couponColour) = K i • (capCup (Ls.get i)).eval id couponColour) →
    colourSum Ω (loopsClosure o B Ls) = (∏ i, K i) • (loopsPairing B Ls).eval id couponColour
  | [], Ω, K, _ =>
    (colourSum_const Ω _).trans <| (one_smul ℂ _).symm.trans
      (by simp [loopsPairing, loopsClosure])
  | L :: Ls, Ω, K, h => by
    classical
    have h₁ := colourSum_loopsClosure B Ls (Ω ∘ Fin.succ) (K ∘ Fin.succ) fun i => h i.succ
    have h₀ := colourSum_loopClosure o L (Ω 0) (h 0)
    refine Eq.trans ?_ (congrArg (· • _) (Fin.prod_univ_succ (n := Ls.length) K).symm)
    exact colourSum_succ_eq_smul Ω (loopsClosure o B Ls) (loopsPairing B Ls) h₁
      [(L, false), (L, true)] [(L, false), (L, true)] (loopClosure o L) (loopPairing L) h₀

end Handles

/-- The line of an edge `V` and its mirror inside an edge `V'` and its mirror. -/
abbrev networkRow (V' V : UnrolledWeightModule r) : List (TangleEnd (UnrolledWeightModule r)) :=
  [(V', true), (V, true), (V, false), (V', false)]

/-- The closed network: the graphs below, a circle round the edge `V` and its mirror, inside the
edge `V'` and its mirror, and the graphs above. -/
def network (o : Bool) (V' V : UnrolledWeightModule r)
    (below : WeightDiagram [] (networkRow V' V)) (U : UnrolledWeightModule r)
    (above : WeightDiagram (networkRow V' V) []) :
    ClosedRibbonGraphDiagram (UnrolledWeightModule r) :=
  (below.comp (((encircling o [(V, true), (V, false)] U).whiskerRight [(V', false)]).whiskerLeft
    [(V', true)])).comp above

set_option maxRecDepth 8000 in
/-- **The value of a network.** With `β` and `γ` the contractions of the graphs below and above
and `K` the multiple of the circle, the value of the network is `K β γ` times the modified
dimension of the outer edge. -/
theorem isExtendedRenormalizedValue_network (o : Bool) {α : ℂ} (hα : α ∈ typicalParameters r)
    (V : UnrolledWeightModule r) (Ω : UnrolledWeightModule r →₀ ℂ) {K β γ : ℂ}
    (hfus : Ω.sum (fun U z => z • (encircling o [(V, true), (V, false)] U :
      WeightDiagram _ _).eval id
      couponColour) = K • (capCup V).eval id couponColour)
    (below : (Fin m → UnrolledWeightModule r) →
      WeightDiagram [] (networkRow (highestWeightModule r α) V))
    (above : (Fin n → UnrolledWeightModule r) →
      WeightDiagram (networkRow (highestWeightModule r α) V) [])
    (Ωb : Fin m → UnrolledWeightModule r →₀ ℂ) (Ωa : Fin n → UnrolledWeightModule r →₀ ℂ)
    (hb : colourSum Ωb below ≫ (((ofGenerator (cap (V, true))).whiskerRight
      [(highestWeightModule r α, false)]).whiskerLeft
      [(highestWeightModule r α, true)] : WeightDiagram _ _).eval id couponColour =
        β • (ofGenerator (cup (highestWeightModule r α, true)) :
          WeightDiagram _ _).eval id couponColour)
    (ha : (((ofGenerator (cup (V, true))).whiskerRight
      [(highestWeightModule r α, false)]).whiskerLeft
      [(highestWeightModule r α, true)] : WeightDiagram _ _).eval id couponColour ≫
        colourSum Ωa above =
        γ • (ofGenerator (cap (highestWeightModule r α, true)) :
          WeightDiagram _ _).eval id couponColour) :
    IsExtendedRenormalizedValue
      (fun c => network o (highestWeightModule r α) V
        (below ((c ∘ Fin.castAdd n) ∘ Fin.castAdd 1)) ((c ∘ Fin.castAdd n) (Fin.natAdd m 0))
        (above (c ∘ Fin.natAdd (m + 1))))
      (Fin.append (Fin.append Ωb fun _ : Fin 1 => Ω) Ωa)
      (K * β * γ * modifiedDim r α) := by
  let circ : (Fin 1 → UnrolledWeightModule r) → WeightDiagram (networkRow (highestWeightModule r α)
    V)
      (networkRow (highestWeightModule r α) V) := fun c =>
    ((encircling o [(V, true), (V, false)] (c 0)).whiskerRight
      [(highestWeightModule r α, false)]).whiskerLeft [(highestWeightModule r α, true)]
  let capW : WeightDiagram (networkRow (highestWeightModule r α) V)
    [(highestWeightModule r α, true), (highestWeightModule r α, false)] :=
    ((ofGenerator (cap (V, true))).whiskerRight [(highestWeightModule r α, false)]).whiskerLeft
      [(highestWeightModule r α, true)]
  let cupW : WeightDiagram [(highestWeightModule r α, true), (highestWeightModule r α, false)]
    (networkRow (highestWeightModule r α) V) :=
    ((ofGenerator (cup (V, true))).whiskerRight [(highestWeightModule r α, false)]).whiskerLeft
      [(highestWeightModule r α, true)]
  -- the circle is a multiple of a maximum followed by a minimum
  have hcirc : colourSum (fun _ : Fin 1 => Ω) circ =
      K • (capW.eval id couponColour ≫ cupW.eval id couponColour) := by
    exact colourSum_whisker_eq_smul (fun _ : Fin 1 => Ω)
      (fun c => encircling o [(V, true), (V, false)] (c 0)) (ofGenerator (cap (V, true)))
      (ofGenerator (cup (V, true))) (by rw [colourSum_one]; exact hfus) _ _
  -- the trace at the line above the circle
  have hα' : Projective (highestWeightModule r α) := projective_of_iso_typical hα (Iso.refl _)
  have hline := isExtendedRenormalizedValue_line (e := (highestWeightModule r α, true))
    (s := (networkRow (highestWeightModule r α) V))
    List.mem_cons_self hα' (fun c : Fin (m + 1) → (UnrolledWeightModule r) =>
      (below (c ∘ Fin.castAdd 1)).comp (circ (c ∘ Fin.natAdd m))) above
    (Fin.append Ωb fun _ : Fin 1 => Ω) Ωa
  rw [colourSum_comp, hcirc] at hline
  have hx : K * β * γ * modifiedDim r α = typicalTrace r _
      (endsObject_mem_ideal (s := (networkRow (highestWeightModule r α) V)) List.mem_cons_self
        hα')
      (colourSum Ωa above ≫ colourSum Ωb below ≫
        (K • (capW.eval id couponColour ≫ cupW.eval id couponColour))) := by
    simp only [Linear.comp_smul, map_smul]
    rw [← Category.assoc (colourSum Ωb below),
      show colourSum Ωb below ≫ capW.eval id couponColour = _ from hb]
    erw [Linear.smul_comp, Linear.comp_smul, map_smul, ← Category.assoc,
      isModifiedTrace_typicalTrace.cyclic _
        (endsObject_mem_ideal (s := [(highestWeightModule r α, true),
          (highestWeightModule r α, false)]) List.mem_cons_self hα'),
      ← Category.assoc, show cupW.eval id couponColour ≫ colourSum Ωa above = _ from ha,
      Linear.smul_comp, map_smul, typicalTrace_cap_comp_cup hα]
    simp only [smul_eq_mul]
    ring
  rw [hx]
  exact hline

/-- `k` full turns on an upward strand. -/
def fullTurns (o : Bool) (V : UnrolledWeightModule r) : ℕ → WeightDiagram [(V, true)] [(V, true)]
  | 0 => SlicedTangle.id _
  | k + 1 => (fullTurns o V k).comp
      ⟨RibbonLevel.fullTurnWord o [(V, true)], RibbonLevel.isPath_fullTurnWord o [(V, true)]⟩

end Canon.UnrolledWeightModule

end
