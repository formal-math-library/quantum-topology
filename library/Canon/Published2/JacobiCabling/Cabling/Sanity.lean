/-
Tests for the cabling of Jacobi diagrams.
-/
import Canon.Jacobi.ParallelStrands
import Canon.Lemmas.Jacobi.StrandResolution.Pull
import Canon.Published2.ChordsAsJacobi
import Canon.Published2.JacobiCabling.Cabling
import Canon.Published2.JacobiCabling.LiftSum.Sanity

/-!
# Tests for the cabling of Jacobi diagrams

* A diagram goes to the sum of its liftings, a chord to the sum of the chords between the components
  over those of its ends, the empty diagram to the empty one. On one interval this is the map of the
  library to diagrams on parallel intervals.
* On intervals it is the cabling of chord diagrams.
* The identity map of a skeleton gives the identity, and cabling twice is cabling along the
  composite map. The degree is kept. On intervals and free legs stacking is respected.
-/

noncomputable section

namespace Published2.JacobiCabling.CablingSanity

open Jacobi TangleSpace TangleDiagram
open Jacobi.SmallDiagram (strandChord)

variable (R : Type*) [CommRing R] {S T : Type} [Fintype T] [DecidableEq T] {κ : S → SiteKind}
  {ν : T → SiteKind} {f : T → Option S} (hf : ∀ t s, f t = some s → ν t = κ s)

/-- Property. The class of a diagram goes to the sum of the classes of its liftings. -/
theorem cabling_of (D : TangleDiagram S) : cabling R f hf (of R κ D) = liftSum R ν f D :=
  lift_of _ _ _ _ _ _ D

/-- Value. A chord between two components goes to the sum of the chords between a component over the
first and a component over the second. -/
theorem cabling_strandChord [DecidableEq S] (a b : S) :
    cabling R f hf (of R κ (strandChord a b)) =
      ∑ t with f t = some a, ∑ u with f u = some b, of R ν (strandChord t u) :=
  (cabling_of R hf _).trans (LiftSumSanity.liftSum_strandChord R ν f a b)

/-- Value. The empty diagram goes to the empty diagram, also when no component lies over one. -/
theorem cabling_empty :
    cabling R f hf (of R κ (TangleDiagram.empty S)) = of R ν (TangleDiagram.empty T) := by
  have : Unique {g : (TangleDiagram.empty S).L → T //
      ∀ l, l ∈ legsUnder (TangleDiagram.empty S) f (g l)} :=
    { default := ⟨fun l => l.elim, fun l => l.elim⟩
      uniq := fun g => Subtype.ext (funext fun l => l.elim) }
  refine (cabling_of R hf _).trans ((Fintype.sum_unique _).trans ?_)
  refine congrArg _ (mk_legs_congr _ (funext fun t => ?_) ..)
  change ((f t).elim [] fun _ => []).filter _ = []
  cases f t <;> rfl

omit [Fintype T] [DecidableEq T] in
/-- The legs of a stack under a component: those of the lower diagram, then those of the upper
one. -/
theorem legsUnder_stack (D E : TangleDiagram S) (f : T → Option S) (t : T) :
    legsUnder (D.stack E) f t =
      (legsUnder D f t).map Sum.inl ++ (legsUnder E f t).map Sum.inr := by
  unfold legsUnder
  cases f t <;> rfl

/-- The ways of moving the legs of a stack: those of its two parts, taken together. -/
def liftingStack (D E : TangleDiagram S) (f : T → Option S) :
    {g : D.L → T // ∀ l, l ∈ legsUnder D f (g l)} × {g : E.L → T // ∀ l, l ∈ legsUnder E f (g l)} ≃
      {g : (D.stack E).L → T // ∀ l, l ∈ legsUnder (D.stack E) f (g l)} :=
  (Equiv.subtypeProdEquivProd (p := fun g : D.L → T => ∀ l, l ∈ legsUnder D f (g l))
      (q := fun g : E.L → T => ∀ l, l ∈ legsUnder E f (g l))).symm.trans <|
    (Equiv.sumArrowEquivProdArrow D.L E.L T).symm.subtypeEquiv fun g => by
      have h (l : D.L ⊕ E.L) (t : T) : l ∈ (legsUnder (D.stack E) f t : List (D.L ⊕ E.L)) ↔
          l ∈ (legsUnder D f t).map Sum.inl ++ (legsUnder E f t).map Sum.inr :=
        iff_of_eq (congrArg (l ∈ ·) (legsUnder_stack D E f t))
      exact (and_congr (forall_congr' fun l => ((h (Sum.inl l) (g.1 l)).trans (by simp)).symm)
        (forall_congr' fun l => ((h (Sum.inr l) (g.2 l)).trans (by simp)).symm)).trans
          ⟨fun h' l => Sum.rec h'.1 h'.2 l, fun h' => ⟨fun l => h' (.inl l), fun l => h' (.inr l)⟩⟩

/-- Property. On intervals and free legs the copies of a stack are the stack of the copies. -/
theorem cabling_stack (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)
    (hν : ∀ t, ν t = SiteKind.interval ∨ ν t = SiteKind.asterisk) (x y : TangleSpace R κ) :
    cabling R f hf (stack R κ hκ x y) =
      stack R ν hν (cabling R f hf x) (cabling R f hf y) := by
  refine LinearMap.congr_fun (LinearMap.congr_fun (f := (stack R κ hκ).compr₂ (cabling R f hf))
    (g := (stack R ν hν).compl₁₂ (cabling R f hf) (cabling R f hf))
    (hom_ext fun D => hom_ext fun E => ?_) x) y
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, stack_of_of, cabling_of]
  simp only [liftSum, LinearMap.sum_apply, map_sum]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (liftingStack D E f) _ _ fun x => ?_).symm
  rw [stack_of_of]
  refine congrArg (of R _) (mk_legs_congr _ (funext fun t => ?_) ..)
  have h (l : List D.L) (m : List E.L) : (l.filter fun l => x.1.1 l = t).map Sum.inl ++
      (m.filter fun l => x.2.1 l = t).map Sum.inr =
        (l.map Sum.inl ++ m.map Sum.inr).filter fun l => Sum.elim x.1.1 x.2.1 l = t := by
    rw [List.filter_append, List.filter_map, List.filter_map]
    rfl
  exact (h _ _).trans (congrArg (List.filter _) (legsUnder_stack D E f t).symm)

/-- Property. The degree is kept. -/
theorem cabling_mem_degreePart {d : ℕ} {x : TangleSpace R κ} (hx : x ∈ degreePart R κ d) :
    cabling R f hf x ∈ degreePart R ν d := by
  refine (Submodule.span_le.2 ?_ : degreePart R κ d ≤ (degreePart R ν d).comap (cabling R f hf)) hx
  rintro _ ⟨D, hD, rfl⟩
  refine Submodule.mem_comap.2 (cabling_of R hf D ▸ Submodule.sum_mem _ fun g _ => ?_)
  exact Submodule.subset_span ⟨lifting D f g.1 g.2, hD, rfl⟩

/-- Property. The identity map of a skeleton gives the identity. -/
theorem cabling_some (κ : T → SiteKind) :
    cabling R some (fun _ _ h => congrArg κ (Option.some.inj h)) = LinearMap.id (R := R) :=
  hom_ext fun D => (cabling_of R _ D).trans (LiftSumSanity.liftSum_some R κ D)

/-- Property. Cabling twice is cabling along the composite map. -/
theorem cabling_comp {U : Type} [Fintype U] [DecidableEq U] {ξ : U → SiteKind} {g : U → Option T}
    (hg : ∀ u t, g u = some t → ξ u = ν t) :
    cabling R g hg ∘ₗ cabling R f hf = cabling R (fun u => (g u).bind f) fun u s h => by
      obtain ⟨t, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
      exact (hg u t h₁).trans (hf t s h₂) := by
  refine hom_ext fun D => ?_
  have hiff : ∀ (a : {a : D.L → T // ∀ l, l ∈ legsUnder D f (a l)}) (b : D.L → U),
      (∀ l, l ∈ legsUnder (lifting D f a.1 a.2) g (b l)) ↔ ∀ l, g (b l) = some (a.1 l) := fun a b =>
    forall_congr' fun l => mem_legsUnder.trans <| (exists_congr fun t => and_congr_right fun _ =>
      LiftSumSanity.mem_lifting_legs l t).trans (by simp)
  refine (congrArg (cabling R g hg) (cabling_of R hf D)).trans ?_
  refine Eq.trans ?_ (cabling_of R _ D).symm
  rw [liftSum, map_sum, liftSum_eq_sum_term]
  simp_rw [cabling_of, liftSum_eq_sum_term]
  change ∑ a : {a : D.L → T // ∀ l, l ∈ legsUnder D f (a l)}, ∑ b : D.L → U,
    term R ξ g (lifting D f a.1 a.2) b = _
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => ?_)
  by_cases hb : ∀ l, l ∈ legsUnder D (fun u => (g u).bind f) (b l)
  · have h₁ : ∀ l, ∃ t, g (b l) = some t ∧ l ∈ legsUnder D f t := fun l => by
      obtain ⟨s, h₂, h₃⟩ := mem_legsUnder.1 (hb l)
      obtain ⟨t, h₄, h₅⟩ := Option.bind_eq_some_iff.1 h₂
      exact ⟨t, h₄, mem_legsUnder.2 ⟨s, h₅, h₃⟩⟩
    choose a ha ha' using h₁
    refine (Fintype.sum_eq_single ⟨a, ha'⟩ fun a' hne => term_of_not R ξ fun h => hne ?_).trans
      ((term_of R ξ ((hiff _ b).2 ha)).trans (Eq.trans (congrArg (of R ξ)
        (mk_legs_congr _ (funext fun u => ?_) ..)) (term_of R ξ hb).symm))
    · exact Subtype.ext (funext fun l =>
        Option.some.inj (((hiff a' b).1 h l).symm.trans (ha l)))
    · change (((g u).elim [] fun t => (legsUnder D f t).filter fun l => a l = t).filter
        fun l => b l = u) = (((g u).bind f).elim [] D.legs).filter fun l => b l = u
      cases hu : g u with
      | none => rfl
      | some t =>
        refine (List.filter_filter ..).trans (List.filter_congr fun l _ => ?_)
        by_cases h : b l = u
        · have h' : a l = t := Option.some.inj ((ha l).symm.trans (h ▸ hu))
          simp [h, h']
        · simp [h]
  · rw [term_of_not R ξ hb]
    refine Finset.sum_eq_zero fun a _ => term_of_not R ξ fun h => hb fun l => ?_
    obtain ⟨s, h₁, h₂⟩ := mem_legsUnder.1 (a.2 l)
    exact mem_legsUnder.2 ⟨s, Option.bind_eq_some_iff.2 ⟨_, (hiff a b).1 h l, h₁⟩, h₂⟩

/-- Recovery. For `n` intervals over one interval it is the map to diagrams on parallel strands. -/
theorem cabling_eq_parallelStrands (n : ℕ) :
    cabling R (fun _ : Fin n => some ()) (fun _ _ _ => rfl) = parallelStrands R n := by
  refine hom_ext fun D => (cabling_of R _ D).trans (Eq.trans ?_ (lift_of _ _ _ _ _ _ D).symm)
  rw [liftSum_eq_sum_term]
  refine Finset.sum_congr rfl fun g _ => term_of R _ fun l => ?_
  obtain ⟨_, h⟩ := D.legs_cover l
  exact h

/-- Property. On intervals it is the cabling of chord diagrams, seen as Jacobi diagrams. -/
theorem cabling_spaceMap [DecidableEq S] (f : T → Option S) (a : StrandChord.ChordAlgebra R S) :
    cabling R f (fun _ _ _ => rfl) (ChordsAsJacobi.spaceMap R (fun _ => false) a) =
      ChordsAsJacobi.spaceMap R (fun _ => false) (StrandChord.ChordAlgebra.pull R f a) := by
  refine Eq.trans ?_ (StrandResolution.chordsToJacobi_pull_eq_strandPull f a).symm
  refine LinearMap.congr_fun (f := cabling R f fun _ _ _ => rfl)
    (g := (Strands.strandPull R f).toLinearMap) (hom_ext fun D => (cabling_of R _ D).trans
      (Eq.trans ?_ (Strands.strandPull_of D).symm)) _
  rw [liftSum_eq_sum_term]
  refine Finset.sum_congr (Finset.ext fun _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
    fun g _ => ?_
  have h : (∀ l, l ∈ legsUnder D f (g l)) ↔ Strands.IsLift f D g :=
    ⟨fun h _ l hl => eq_some_of_mem (h l) hl, fun h l => by
      obtain ⟨s, hs⟩ := D.legs_cover l
      exact mem_legsUnder.2 ⟨s, h s l hs, hs⟩⟩
  by_cases hg : Strands.IsLift f D g
  · rw [term_of R _ (h.2 hg), Strands.liftTerm_of hg]
    refine congrArg (of R _) (mk_legs_congr _ (funext fun t => ?_) ..)
    exact List.filter_congr fun l _ => by simp
  · rw [term_of_not R _ (mt h.1 hg), Strands.liftTerm_of_not hg]

end Published2.JacobiCabling.CablingSanity

end
