/-
Tests for link diagrams with labelled components and for their Reidemeister moves.
-/
import Canon.Published.LinkDiagram.Labelled
import Canon.Diagram.Linking
import Canon.Diagram.Reidemeister.Sanity
import Canon.Diagram.ReidemeisterEquivalence
import Canon.Lemmas.Diagram.LoopsAmong
import Canon.Lemmas.Diagram.MoveComponents
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Diagram.OrientedMoves
import Canon.Lemmas.Diagram.SignRestrict
import Canon.Lemmas.LinkPoly.KauffmanStacking
import Mathlib.Tactic

namespace Published.LinkDiagram.Labelled

open Diagram Diagram.PD LinkPoly.KauffmanDescent

namespace Sanity

variable {ι : Type*}

/-! ### Comparison with the moves of oriented diagrams -/

/-- A labelled diagram without its labels. -/
def forget (X : Labelled ι) : Σ D : PD, D.Orientation := ⟨X.code, X.orientation⟩

/-- The labelling of the components of a labelled diagram, as an embedding. -/
def labelling (X : Labelled ι) : X.code.Component ↪ ι := ⟨X.label, X.label_injective⟩

/-- Two injective families with one index set, in finite types of the same size, are matched by a
bijection of these types. -/
theorem exists_equiv_of_injective {A B W : Type*} [Fintype A] [Fintype B]
    (hcard : Fintype.card A = Fintype.card B) {h : W → A} {g : W → B} (hh : Function.Injective h)
    (hg : Function.Injective g) : ∃ φ : A ≃ B, ∀ w, φ (h w) = g w := by
  classical
  obtain ⟨φ, hφ⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (α := A) (s := Set.range h)
    (t := (Finset.univ : Finset B)) (f := Function.extend h g (Fintype.equivOfCardEq hcard))
    (by rw [Finset.card_univ, hcard]) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
      rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ hw
      rw [hh.extend_apply, hh.extend_apply] at hw
      rw [hg hw])
  refine ⟨φ.trans (Equiv.subtypeUnivEquiv fun x => Finset.mem_univ x), fun w => ?_⟩
  have := hφ (h w) ⟨w, rfl⟩
  rw [hh.extend_apply] at this
  exact this

/-- **A move matches the components.**  Let the darts of a diagram `D` be matched with darts of a
diagram `D'` with equally many components, darts on one component with darts on one component, and
let the components of `D'` without crossings be matched with some of `D`.  Then the two matchings
extend to a bijection of all components. -/
theorem exists_componentEquiv {D D' : PD} {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    (hcard : D.numComponentsB = D'.numComponentsB)
    (hc : ∀ d d', D'.componentOf (relabelDart f r d) = D'.componentOf (relabelDart f r d') ↔
      D.componentOf d = D.componentOf d')
    {g : Fin D'.loops → Fin D.loops} (hg : Function.Injective g) :
    ∃ φ : D.Component ≃ D'.Component,
      (∀ d, φ (D.componentOf d) = D'.componentOf (relabelDart f r d)) ∧
        ∀ l, φ (D.loopComponent (g l)) = D'.loopComponent l := by
  have hlift : ∀ d d', D.componentSetoid d d' →
      D'.componentOf (relabelDart f r d) = D'.componentOf (relabelDart f r d') := fun d d' h =>
    (hc d d').2 ((D.componentOf_eq_iff_rel d d').2 h)
  obtain ⟨φ, hφ⟩ := exists_equiv_of_injective (A := D.Component) (B := D'.Component)
    (W := Quotient D.componentSetoid ⊕ Fin D'.loops)
    (by rw [D.card_component, D'.card_component, hcard])
    (h := Sum.elim Sum.inl fun l => D.loopComponent (g l))
    (g := Sum.elim (Quotient.lift (fun d => D'.componentOf (relabelDart f r d)) hlift)
      D'.loopComponent)
    (by
      rintro (a | l) (b | m) h
      · exact congrArg Sum.inl (Sum.inl_injective h)
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · exact congrArg Sum.inr (hg (D.loopComponent_injective h)))
    (by
      rintro (a | l) (b | m) h
      · induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
        exact congrArg Sum.inl (Quotient.sound ((D.componentOf_eq_iff_rel a b).1 ((hc a b).1 h)))
      · induction a using Quotient.inductionOn with | _ a =>
        exact absurd h (D'.componentOf_ne_loopComponent _ m)
      · induction b using Quotient.inductionOn with | _ b =>
        exact absurd h.symm (D'.componentOf_ne_loopComponent _ l)
      · exact congrArg Sum.inr (D'.loopComponent_injective h))
  exact ⟨φ, fun d => hφ (Sum.inl (Quotient.mk _ d)), fun l => hφ (Sum.inr l)⟩

/-- When a matching of darts carries the labels, the components without crossings of the second
diagram are among those of the first, with their directions if the directions agree. -/
theorem loopsAmong_of_carries {X Y : Labelled ι} {f : X.code.Crossing → Y.code.Crossing}
    {r : X.code.Crossing → ZMod 4} (h : X.Carries Y f r)
    (hl : ∀ k l, X.label (X.code.loopComponent k) = Y.label (Y.code.loopComponent l) →
      X.orientation.loopDir k = Y.orientation.loopDir l) : LoopsAmong (forget Y) (forget X) := by
  have key : ∀ l, ∃ k, X.label (X.code.loopComponent k) = Y.label (Y.code.loopComponent l) := by
    intro l
    obtain ⟨a, ha⟩ : Y.label (Y.code.loopComponent l) ∈ Set.range X.label := h.1 ▸ ⟨_, rfl⟩
    rcases X.code.exists_eq_componentOf_or_loopComponent a with ⟨d, rfl⟩ | ⟨k, rfl⟩
    · rw [← h.2.2 d.1 d.2] at ha
      exact absurd (Y.label_injective ha) (Y.code.componentOf_ne_loopComponent _ l)
    · exact ⟨k, ha⟩
  choose g hg using key
  refine loopsAmong_of_injective (X := forget X) (Y := forget Y) g (fun l m hlm => ?_)
    fun l => hl _ _ (hg l)
  have h1 := hg l
  rw [hlm, hg m] at h1
  exact (Y.code.loopComponent_injective (Y.label_injective h1)).symm

/-- Without the labels, a Reidemeister move of labelled diagrams is a Reidemeister move of oriented
diagrams, of one of the sixteen oriented forms. -/
theorem exists_isOrientedReidemeisterMove {X Y : Labelled ι} (h : X.IsReidemeisterMove Y) :
    ∃ τ, IsOrientedReidemeisterMove τ (forget X) (forget Y) := by
  have curl : ∀ {X Y : Labelled ι}, X.AddsCurl Y →
      (∀ k l, X.label (X.code.loopComponent k) = Y.label (Y.code.loopComponent l) →
        X.orientation.loopDir k = Y.orientation.loopDir l) →
      ∃ τ, IsOrientedReidemeisterMove τ (forget X) (forget Y) := by
    rintro X Y ⟨d, hd, f, r, he, hc⟩ hl
    obtain ⟨σ, hσ⟩ := Reidemeister.exists_isOrientedReidemeisterMove_of_curl
      (X := forget X) (Y := forget Y) hd ⟨f, r, he, hc.2.1⟩ (loopsAmong_of_carries hc hl)
    exact ⟨_, hσ⟩
  have bigon : ∀ {X Y : Labelled ι}, X.AddsBigon Y →
      (∀ k l, X.label (X.code.loopComponent k) = Y.label (Y.code.loopComponent l) →
        X.orientation.loopDir k = Y.orientation.loopDir l) →
      ∃ τ, IsOrientedReidemeisterMove τ (forget X) (forget Y) := by
    rintro X Y ⟨a, b, hab, h1, h2, ho, f, r, he, hc⟩ hl
    obtain ⟨σ, hσ⟩ := Reidemeister.exists_isOrientedReidemeisterMove_of_bigon
      (X := forget X) (Y := forget Y) hab h1 h2 ho ⟨f, r, he, hc.2.1⟩ (loopsAmong_of_carries hc hl)
    exact ⟨_, hσ⟩
  have flip : ∀ {X Y : Labelled ι}, X.FlipsTriangle Y →
      (∀ k l, X.label (X.code.loopComponent k) = Y.label (Y.code.loopComponent l) →
        X.orientation.loopDir k = Y.orientation.loopDir l) →
      ∃ τ, IsOrientedReidemeisterMove τ (forget X) (forget Y) := by
    rintro X Y ⟨hloops, a, b, c, hab, hbc, hac, h1, h2, h3, ho, e, r, he, hov, hc⟩ hl
    obtain ⟨σ, hσ⟩ := Reidemeister.exists_isOrientedReidemeisterMove_of_triangle
      (X := forget X) (Y := forget Y) hab hbc hac h1 h2 h3 ho ⟨hloops, e, r, he, hov, hc.2.1⟩
      (loopsAmong_of_carries hc hl)
    exact ⟨_, hσ⟩
  have symm : ∀ {X Y : Labelled ι}, (∃ τ, IsOrientedReidemeisterMove τ (forget X) (forget Y)) →
      ∃ τ, IsOrientedReidemeisterMove τ (forget Y) (forget X) :=
    fun ⟨τ, h⟩ => ⟨τ, Reidemeister.isOrientedReidemeisterMove_comm.1 h⟩
  obtain ⟨h, hl⟩ := h
  have hl' : ∀ k l, Y.label (Y.code.loopComponent k) = X.label (X.code.loopComponent l) →
      Y.orientation.loopDir k = X.orientation.loopDir l := fun k l hkl => (hl l k hkl.symm).symm
  rcases h with (h | h) | (h | h) | h | h
  · exact curl h hl
  · exact symm (curl h hl')
  · exact bigon h hl
  · exact symm (bigon h hl')
  · exact flip h hl
  · exact symm (flip h hl')

/-- A move of oriented diagrams matches the components of the smaller diagram `S` with those of the
larger diagram `B`, in such a way that matched components without crossings have one direction. -/
theorem exists_matching {S B : Σ D : PD, D.Orientation} {f : S.1.Crossing → B.1.Crossing}
    {r : S.1.Crossing → ZMod 4} (hcard : S.1.numComponentsB = B.1.numComponentsB)
    (hc : ∀ d d', B.1.componentOf (relabelDart f r d) = B.1.componentOf (relabelDart f r d') ↔
      S.1.componentOf d = S.1.componentOf d') (hl : LoopsAmong B S) :
    ∃ φ : S.1.Component ≃ B.1.Component,
      (∀ x i, φ (S.1.componentOf (x, i)) = B.1.componentOf (f x, i + r x)) ∧
        ∀ k l, φ (S.1.loopComponent k) = B.1.loopComponent l → S.2.loopDir k = B.2.loopDir l := by
  obtain ⟨g, hg, hdir⟩ := loopsAmong_iff_exists_injective.1 hl
  obtain ⟨φ, h1, h2⟩ := exists_componentEquiv hcard hc hg
  refine ⟨φ, fun x i => h1 (x, i), fun k l h => ?_⟩
  rw [← h2 l] at h
  rw [S.1.loopComponent_injective (φ.injective h), hdir]

/-- A bijection of the components that extends a matching of darts, and carries labels to labels,
makes the matching carry the labels of the diagrams. -/
theorem carries_of_matching {X Y : Labelled ι} {f : X.code.Crossing → Y.code.Crossing}
    {r : X.code.Crossing → ZMod 4} (φ : X.code.Component ≃ Y.code.Component)
    (h : ∀ a, Y.label (φ a) = X.label a)
    (h1 : ∀ x i, φ (X.code.componentOf (x, i)) = Y.code.componentOf (f x, i + r x))
    (hout : ∀ x i, Y.orientation.out (f x, i + r x) = X.orientation.out (x, i)) :
    X.Carries Y f r := by
  refine ⟨?_, hout, fun x i => by rw [← h1, h]⟩
  rw [← φ.surjective.range_comp]
  exact congrArg Set.range (funext fun a => (h a).symm)

/-- Crossings of an oriented diagram are erased.  Labels of either diagram can be carried to the
other one, in such a way that the components keep their labels. -/
theorem exists_erasesTo {S B : Σ D : PD, D.Orientation} {cs : List B.1.Crossing} (hcs : cs.Nodup)
    (he : B.1.ErasesCarrying cs S.1 B.2.out S.2.out) (hl : LoopsAmong B S) :
    (∀ l : S.1.Component ↪ ι, ∃ l' : B.1.Component ↪ ι,
      (⟨B.1, B.2, l', l'.injective⟩ : Labelled ι).ErasesTo cs ⟨S.1, S.2, l, l.injective⟩ ∧
        ∀ k m, l (S.1.loopComponent k) = l' (B.1.loopComponent m) →
          S.2.loopDir k = B.2.loopDir m) ∧
      ∀ l' : B.1.Component ↪ ι, ∃ l : S.1.Component ↪ ι,
        (⟨B.1, B.2, l', l'.injective⟩ : Labelled ι).ErasesTo cs ⟨S.1, S.2, l, l.injective⟩ ∧
          ∀ k m, l (S.1.loopComponent k) = l' (B.1.loopComponent m) →
            S.2.loopDir k = B.2.loopDir m := by
  obtain ⟨f, r, he, hout⟩ := he
  obtain ⟨φ, h1, h2⟩ := exists_matching (he.numComponents_eq hcs)
    (componentOf_relabelDart_eq_iff hcs he) hl
  refine ⟨fun l => ⟨φ.symm.toEmbedding.trans l, ⟨f, r, he, carries_of_matching
    (X := ⟨S.1, S.2, l, l.injective⟩) (Y := ⟨B.1, B.2, _, (φ.symm.toEmbedding.trans l).injective⟩) φ
      (fun a => congrArg l (φ.symm_apply_apply a)) h1 hout⟩, fun k m h => h2 k m ?_⟩,
    fun l' => ⟨φ.toEmbedding.trans l', ⟨f, r, he, carries_of_matching
      (X := ⟨S.1, S.2, _, (φ.toEmbedding.trans l').injective⟩)
      (Y := ⟨B.1, B.2, l', l'.injective⟩) φ (fun a => rfl) h1 hout⟩,
      fun k m h => h2 k m (l'.injective h)⟩⟩
  rw [l.injective h]
  exact φ.apply_symm_apply _

/-- When a strand is moved across a triangle, two darts lie on one component afterwards exactly when
they do before. -/
theorem componentOf_eq_iff_of_flip {D D' : PD} {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) (hl : D.loops = D'.loops) (e : D.Crossing ≃ D'.Crossing)
    (r : D.Crossing → ZMod 4) (he : ∀ x i, D'.edge (e x, i + r x) =
      (e (D.flipEdge a b c (x, i)).1, (D.flipEdge a b c (x, i)).2 + r (D.flipEdge a b c (x, i)).1))
    (ho : ∀ x i, D'.isOver (e x, i + r x) = D.isOver (x, i)) (d d' : D.Dart) :
    D'.componentOf (relabelDart e r d) = D'.componentOf (relabelDart e r d') ↔
      D.componentOf d = D.componentOf d' := by
  have hv : D'.ErasesVia [] (D.flipTriangle a b c) e r := by
    refine ⟨hl, e.injective, fun b => ?_, fun x i => ?_, ho⟩
    · simpa using ⟨e.symm b, e.apply_symm_apply b⟩
    · rw [flipTriangle_edge hab hbc hac h₁ h₂ h₃]
      exact he x i
  rw [← componentOf_trianglePerm hab hbc hac h₁ h₂ h₃ d,
    ← componentOf_trianglePerm hab hbc hac h₁ h₂ h₃ d',
    ← componentOf_flipTriangle_eq_iff hab hbc hac h₁ h₂ h₃]
  exact componentOf_relabelDart_eq_iff List.nodup_nil hv d d'

/-- A strand of an oriented diagram is moved across a triangle.  Labels of either diagram can be
carried to the other one, in such a way that the components keep their labels. -/
theorem exists_flipsTriangle {S B : Σ D : PD, D.Orientation} {a b c : S.1.Dart} (hab : a.1 ≠ b.1)
    (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : S.1.edge (S.1.rot a) = b)
    (h₂ : S.1.edge (S.1.rot b) = c) (h₃ : S.1.edge (S.1.rot c) = a)
    (ho : ¬ (S.1.isOver a = S.1.isOver b ∧ S.1.isOver b = S.1.isOver c))
    (h : S.1.FlipsAtCarrying a b c B.1 S.2.out B.2.out) (hl : LoopsAmong B S) :
    (∀ l : S.1.Component ↪ ι, ∃ l' : B.1.Component ↪ ι,
      (⟨S.1, S.2, l, l.injective⟩ : Labelled ι).FlipsTriangle ⟨B.1, B.2, l', l'.injective⟩ ∧
        ∀ k m, l (S.1.loopComponent k) = l' (B.1.loopComponent m) →
          S.2.loopDir k = B.2.loopDir m) ∧
      ∀ l' : B.1.Component ↪ ι, ∃ l : S.1.Component ↪ ι,
        (⟨S.1, S.2, l, l.injective⟩ : Labelled ι).FlipsTriangle ⟨B.1, B.2, l', l'.injective⟩ ∧
          ∀ k m, l (S.1.loopComponent k) = l' (B.1.loopComponent m) →
            S.2.loopDir k = B.2.loopDir m := by
  have hF := h.flipsAt
  obtain ⟨hloops, e, r, he, hov, hout⟩ := h
  obtain ⟨φ, h1, h2⟩ := exists_matching (hF.numComponents_eq hab hbc hac)
    (componentOf_eq_iff_of_flip hab hbc hac h₁ h₂ h₃ hloops e r he hov) hl
  refine ⟨fun l => ⟨φ.symm.toEmbedding.trans l, ⟨hloops, a, b, c, hab, hbc, hac, h₁, h₂, h₃, ho, e,
      r, he, hov, carries_of_matching (X := ⟨S.1, S.2, l, l.injective⟩)
        (Y := ⟨B.1, B.2, _, (φ.symm.toEmbedding.trans l).injective⟩) φ
        (fun a => congrArg l (φ.symm_apply_apply a)) h1 hout⟩, fun k m h => h2 k m ?_⟩,
    fun l' => ⟨φ.toEmbedding.trans l', ⟨hloops, a, b, c, hab, hbc, hac, h₁, h₂, h₃, ho, e, r, he,
      hov, carries_of_matching (X := ⟨S.1, S.2, _, (φ.toEmbedding.trans l').injective⟩)
        (Y := ⟨B.1, B.2, l', l'.injective⟩) φ
        (fun a => rfl) h1 hout⟩, fun k m h => h2 k m (l'.injective h)⟩⟩
  rw [l.injective h]
  exact φ.apply_symm_apply _

/-- **Every Reidemeister move carries labels.**  If an oriented diagram without labels is obtained
by a Reidemeister move from a labelled one, it can be labelled so that the components keep their
labels under the move. -/
theorem exists_isReidemeisterMove (X : Labelled ι)
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} {Z : Σ D : PD, D.Orientation}
    (h : IsOrientedReidemeisterMove τ (forget X) Z) :
    ∃ l : Z.1.Component ↪ ι, X.IsReidemeisterMove ⟨Z.1, Z.2, l, l.injective⟩ := by
  have symm : ∀ {l : Z.1.Component ↪ ι},
      (∀ k m, l (Z.1.loopComponent k) = X.label (X.code.loopComponent m) →
        Z.2.loopDir k = X.orientation.loopDir m) →
      ∀ k m, X.label (X.code.loopComponent k) = l (Z.1.loopComponent m) →
        X.orientation.loopDir k = Z.2.loopDir m := fun h k m hkm => (h m k hkm.symm).symm
  rcases τ with σ | σ | σ
  · rcases h with ⟨⟨d, hd, -, -, he⟩, hl⟩ | ⟨⟨d, hd, -, -, he⟩, hl⟩
    · obtain ⟨l, h1, h2⟩ :=
        (exists_erasesTo (ι := ι) (List.nodup_singleton _) he hl).1 (labelling X)
      exact ⟨l, Or.inl (Or.inl ⟨d, hd, h1⟩), h2⟩
    · obtain ⟨l, h1, h2⟩ :=
        (exists_erasesTo (ι := ι) (List.nodup_singleton _) he hl).2 (labelling X)
      exact ⟨l, Or.inl (Or.inr ⟨d, hd, h1⟩), symm h2⟩
  · rcases h with ⟨⟨⟨a, b, hab, h1, h2, ha, hb, -, -, he⟩, -⟩, hl⟩ |
      ⟨⟨⟨a, b, hab, h1, h2, ha, hb, -, -, he⟩, -⟩, hl⟩
    · obtain ⟨l, h3, h4⟩ := (exists_erasesTo (ι := ι) (by simpa using hab) he hl).1 (labelling X)
      exact ⟨l, Or.inr (Or.inl (Or.inl ⟨a, b, hab, h1, h2,
        fun h => absurd (ha.symm.trans (h.trans hb)) (by decide), h3⟩)), h4⟩
    · obtain ⟨l, h3, h4⟩ := (exists_erasesTo (ι := ι) (by simpa using hab) he hl).2 (labelling X)
      exact ⟨l, Or.inr (Or.inl (Or.inr ⟨a, b, hab, h1, h2,
        fun h => absurd (ha.symm.trans (h.trans hb)) (by decide), h3⟩)), symm h4⟩
  · rcases h with ⟨⟨a, b, c, hab, hbc, hac, h1, h2, h3, ha, hc, -, -, -, he⟩, hl⟩ |
      ⟨⟨a, b, c, hab, hbc, hac, h1, h2, h3, ha, hc, -, -, -, he⟩, hl⟩
    · obtain ⟨l, h4, h5⟩ := (exists_flipsTriangle (ι := ι) hab hbc hac h1 h2 h3
        (by rw [ha, hc]; rintro ⟨h, h'⟩; simp [← h] at h') he hl).1 (labelling X)
      exact ⟨l, Or.inr (Or.inr (Or.inl h4)), h5⟩
    · obtain ⟨l, h4, h5⟩ := (exists_flipsTriangle (ι := ι) hab hbc hac h1 h2 h3
        (by rw [ha, hc]; rintro ⟨h, h'⟩; simp [← h] at h') he hl).2 (labelling X)
      exact ⟨l, Or.inr (Or.inr (Or.inr h4)), symm h5⟩

/-- A relabelling of the code of a labelled diagram, with the directions at the crossings, carries
the labels to the other code. -/
theorem exists_iso (X : Labelled ι) {Z : Σ D : PD, D.Orientation}
    (h : IsoCarrying X.code Z.1 X.orientation.out Z.2.out) :
    ∃ l : Z.1.Component ↪ ι, X.Iso ⟨Z.1, Z.2, l, l.injective⟩ := by
  obtain ⟨hloops, e, r, he, hov, hout⟩ := h
  have hv : Z.1.ErasesVia [] X.code e r :=
    ⟨hloops, e.injective, fun b => by simpa using ⟨e.symm b, e.apply_symm_apply b⟩, he, hov⟩
  obtain ⟨φ, h1, -⟩ := exists_componentEquiv (hv.numComponents_eq List.nodup_nil)
    (componentOf_relabelDart_eq_iff List.nodup_nil hv) (Fin.cast_injective hloops.symm)
  exact ⟨φ.symm.toEmbedding.trans (labelling X), hloops, e, r, he, hov, carries_of_matching
    (Y := ⟨Z.1, Z.2, _, (φ.symm.toEmbedding.trans (labelling X)).injective⟩) φ
      (fun a => congrArg X.label (φ.symm_apply_apply a)) (fun x i => h1 (x, i)) hout⟩

/-- Without the labels, equivalent labelled diagrams are equivalent oriented diagrams. -/
theorem orientedReidemeisterEquivalent {X Y : Labelled ι} (h : X.ReidemeisterEquivalent Y) :
    OrientedReidemeisterEquivalent Set.univ (forget X) (forget Y) := by
  induction h with
  | rel X Y h =>
    rcases h with ⟨hl, e, r, he, hov, hc⟩ | h
    · exact .of_isoCarrying ⟨hl, e, r, he, hov, hc.2.1⟩
    · obtain ⟨τ, hτ⟩ := exists_isOrientedReidemeisterMove h
      exact .of_isOrientedReidemeisterMove (Set.mem_univ τ) hτ
  | refl X => exact .refl _ _
  | symm X Y _ ih => exact ih.symm
  | trans X Y Z _ _ ih ih' => exact ih.trans ih'

/-- **Labels can be carried along every sequence of Reidemeister moves.** -/
theorem exists_reidemeisterEquivalent (X : Labelled ι) {Z : Σ D : PD, D.Orientation}
    (h : OrientedReidemeisterEquivalent Set.univ (forget X) Z) :
    ∃ l : Z.1.Component ↪ ι, X.ReidemeisterEquivalent ⟨Z.1, Z.2, l, l.injective⟩ := by
  induction h with
  | refl => exact ⟨labelling X, Relation.EqvGen.refl X⟩
  | tail _ hstep ih =>
    obtain ⟨l, hl⟩ := ih
    rcases hstep with h | ⟨τ, -, h⟩
    · obtain ⟨l', h'⟩ := exists_iso ⟨_, _, l, l.injective⟩ h
      exact ⟨l', hl.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl h'))⟩
    · obtain ⟨l', h'⟩ := exists_isReidemeisterMove ⟨_, _, l, l.injective⟩ h
      exact ⟨l', hl.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr h'))⟩

/-! ### Linking numbers -/

/-- The linking number of the components labelled `p` and `q`: the sum of the signs of the crossings
at which the first passes over the second. -/
def linkingOf [DecidableEq ι] (X : Labelled ι) (p q : ι) : ℤ :=
  ∑ c, if X.label (X.code.overComponent c) = p ∧ X.label (X.code.underComponent c) = q then
    X.code.sign X.orientation c else 0

/-- It is the linking number of the two components in the diagram. -/
theorem linkingOf_label [DecidableEq ι] (X : Labelled ι) (a b : X.code.Component) :
    linkingOf X (X.label a) (X.label b) = X.code.linking X.orientation a b := by
  unfold linkingOf PD.linking
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun c _ => by simp only [X.label_injective.eq_iff]

/-- When crossings are erased, the linking number loses the contributions of these crossings. -/
theorem linkingOf_eq_add [DecidableEq ι] {X Y : Labelled ι} {f : X.code.Crossing → Y.code.Crossing}
    {r : X.code.Crossing → ZMod 4} (hf : Function.Injective f) {cs : List Y.code.Crossing}
    (hcs : ∀ b, b ∈ cs ↔ ∀ x, f x ≠ b)
    (hover : ∀ x i, Y.code.isOver (f x, i + r x) = X.code.isOver (x, i)) (hc : X.Carries Y f r)
    (p q : ι) : linkingOf Y p q = linkingOf X p q + ∑ c ∈ cs.toFinset,
      if Y.label (Y.code.overComponent c) = p ∧ Y.label (Y.code.underComponent c) = q then
        Y.code.sign Y.orientation c else 0 := by
  have hcompl : cs.toFinset = (Finset.univ.image f)ᶜ := by
    ext b
    simp [hcs b]
  unfold linkingOf
  rw [hcompl, ← Finset.sum_add_sum_compl (Finset.univ.image f),
    Finset.sum_image fun a _ b _ h => hf h]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [label_overComponent_of_carried (lab' := Y.label) (lab := X.label) (hover x) (hc.2.2 x),
    label_underComponent_of_carried (lab' := Y.label) (lab := X.label) (hover x) (hc.2.2 x),
    sign_eq_of_dart_eq X.orientation Y.orientation x (f x) (r x) (hover x) (hc.2.1 x)]

/-- **The linking number of two labelled components is an invariant** of the Reidemeister moves that
keep the labels. -/
theorem linkingOf_eq [DecidableEq ι] {X Y : Labelled ι} (h : X.ReidemeisterEquivalent Y) {p q : ι}
    (hpq : p ≠ q) : linkingOf X p q = linkingOf Y p q := by
  have curl : ∀ {X Y : Labelled ι}, X.AddsCurl Y → linkingOf X p q = linkingOf Y p q := by
    rintro X Y ⟨d, hd, f, r, he, hc⟩
    have h1 := Y.code.componentOf_edge d
    rw [hd, componentOf_eq_ite, componentOf_eq_ite, show Y.code.isOver (Y.code.rot d) = _ from
      Y.code.isOver_rot d.1 d.2] at h1
    have h2 : Y.code.overComponent d.1 = Y.code.underComponent d.1 := by
      cases h3 : Y.code.isOver d <;> simp [h3, rot] at h1
      exacts [h1, h1.symm]
    rw [linkingOf_eq_add he.2.1 he.2.2.1 he.2.2.2.2 hc, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.sum_singleton, h2, if_neg fun h => hpq (h.1.symm.trans h.2), add_zero]
  have bigon : ∀ {X Y : Labelled ι}, X.AddsBigon Y → linkingOf X p q = linkingOf Y p q := by
    rintro X Y ⟨a, b, hab, h1, h2, ho, f, r, he, hc⟩
    have h3 := Y.code.componentOf_edge (Y.code.rot a)
    have h4 := Y.code.componentOf_edge (Y.code.rot b)
    rw [h1, componentOf_eq_ite, componentOf_eq_ite, show Y.code.isOver (Y.code.rot a) = _ from
      Y.code.isOver_rot a.1 a.2] at h3
    rw [h2, componentOf_eq_ite, componentOf_eq_ite, show Y.code.isOver (Y.code.rot b) = _ from
      Y.code.isOver_rot b.1 b.2] at h4
    have h5 : Y.code.overComponent b.1 = Y.code.overComponent a.1 ∧
        Y.code.underComponent b.1 = Y.code.underComponent a.1 := by
      cases h6 : Y.code.isOver a <;> cases h7 : Y.code.isOver b <;> simp [h6, h7, rot] at h3 h4 ho
      exacts [⟨h3, h4.symm⟩, ⟨h4.symm, h3⟩]
    rw [linkingOf_eq_add he.2.1 he.2.2.1 he.2.2.2.2 hc, List.toFinset_cons, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, Finset.sum_pair hab, h5.1, h5.2]
    have h6 := Y.code.sign_add_sign_of_bigon Y.orientation a b h1 h2 ho
    split_ifs
    · rw [h6, add_zero]
    · rw [add_zero, add_zero]
  have whole : ∀ {X Y : Labelled ι} (e : X.code.Crossing ≃ Y.code.Crossing)
      {r : X.code.Crossing → ZMod 4},
      (∀ x i, Y.code.isOver (e x, i + r x) = X.code.isOver (x, i)) → X.Carries Y e r →
      linkingOf X p q = linkingOf Y p q := by
    intro X Y e r ho hc
    rw [linkingOf_eq_add (cs := []) e.injective
      (fun b => by simpa using ⟨e.symm b, e.apply_symm_apply b⟩) ho hc]
    simp
  induction h with
  | rel X Y h =>
    rcases h with ⟨-, e, r, -, ho, hc⟩ | ⟨(h | h) | (h | h) | h | h, -⟩
    · exact whole e ho hc
    · exact curl h
    · exact (curl h).symm
    · exact bigon h
    · exact (bigon h).symm
    · obtain ⟨-, a, b, c, -, -, -, -, -, -, -, e, r, -, ho, hc⟩ := h
      exact whole e ho hc
    · obtain ⟨-, a, b, c, -, -, -, -, -, -, -, e, r, -, ho, hc⟩ := h
      exact (whole e ho hc).symm
  | refl X => rfl
  | symm X Y _ ih => exact ih.symm
  | trans X Y Z _ _ ih ih' => exact ih.trans ih'

/-! ### Examples -/

/-- The labels of the components that are read off labels of the darts, the same along every arc and
across every crossing, and labels of the components without crossings. -/
def labelOf {D : PD} (g : D.Dart → ι) (hg : ∀ d, g (D.edge d) = g d ∧ g (D.opp d) = g d)
    (m : Fin D.loops → ι) : D.Component → ι :=
  Sum.elim (Quotient.lift g fun d d' h => D.eq_of_componentOf_eq g (fun d => (hg d).1)
    (fun d => (hg d).2) ((D.componentOf_eq_iff_rel d d').2 h)) m

open Example

/-- Two circles that cross twice, beside `k` other circles; `u` tells which of the two is the upper
one at each crossing.  If it is not the same one, the two circles form a Hopf link. -/
def twoCircles (u : Fin 2 → Bool) (k : ℕ) : PD :=
  ⟨2, hopfEdge, hopfEdge_edge, hopfEdge_ne, overOfOdd u, overOfOdd_rot u, k⟩

/-- The darts on the first of the two circles. -/
def onFirst (d : Fin 2 × ZMod 4) : Bool := (d.2 = 1 ∨ d.2 = 3) ↔ d.1 = 0

/-- The arcs and the crossings join darts of one circle. -/
theorem onFirst_eq : ∀ d : Fin 2 × ZMod 4,
    onFirst (hopfEdge d) = onFirst d ∧ onFirst (d.1, d.2 + 2) = onFirst d := by
  decide

/-- Labels of the components: `a` and `b` on the two circles that cross, and `m` on the others. -/
def circleLabels (u : Fin 2 → Bool) (a b : ι) {k : ℕ} (m : Fin k → ι) :
    (twoCircles u k).Component → ι :=
  labelOf (D := twoCircles u k) (fun d => if onFirst d then a else b)
    (fun d => ⟨by rw [← (onFirst_eq d).1]; rfl, by rw [← (onFirst_eq d).2]; rfl⟩) m

/-- The Hopf link beside a circle, with the two components of the Hopf link labelled `a` and `b`,
the circle labelled `c`, and the directions `o` on the Hopf link. -/
def chain (o : hopf.Orientation) (a b c : Fin 3)
    (h : Function.Injective (circleLabels (fun _ => true) a b ![c])) : Labelled (Fin 3) :=
  ⟨twoCircles (fun _ => true) 1, ⟨o.out, o.out_edge, o.out_opp, fun _ => true⟩, _, h⟩

/-- **The labels matter.**  The Hopf link beside a circle can be labelled so that the components `0`
and `1` are linked or so that `0` and `2` are linked.  The two labelled diagrams are not equivalent,
although they are one and the same diagram without the labels. -/
theorem not_reidemeisterEquivalent_chain :
    ¬ (chain hopfOrientation 0 1 2 (by decide)).ReidemeisterEquivalent
        (chain hopfOrientation 0 2 1 (by decide)) ∧
      forget (chain hopfOrientation 0 1 2 (by decide)) =
        forget (chain hopfOrientation 0 2 1 (by decide)) := by
  refine ⟨fun h => ?_, rfl⟩
  have h1 := linkingOf_eq h (p := 0) (q := 1) (by decide)
  revert h1
  decide

/-- The two components of the Hopf link can be exchanged; a component of the Hopf link and the
circle beside it cannot, and one component of the Hopf link alone cannot be turned round. -/
theorem iso_chain :
    (chain hopfOrientation 0 1 2 (by decide)).Iso (chain hopfOrientation 1 0 2 (by decide)) ∧
      ¬ (chain hopfOrientation 0 1 2 (by decide)).Iso (chain hopfOrientation 0 2 1 (by decide)) ∧
      ¬ (chain hopfOrientation 0 1 2 (by decide)).Iso
        (chain hopfOrientationNeg 0 1 2 (by decide)) := by
  decide

/-- Different components have different labels: one label does not suffice for the Hopf link. -/
theorem not_exists_labelled_hopf : ¬ ∃ X : Labelled Unit, X.code = hopf := by
  rintro ⟨⟨D, o, l, hl⟩, rfl⟩
  have h := Fintype.card_le_of_injective l hl
  revert h
  decide

/-- An oriented diagram of a knot with the label `p`. -/
def knot (Z : Σ D : PD, D.Orientation) (p : ℕ) (h : ∀ a b : Z.1.Component, a = b) : Labelled ℕ :=
  ⟨Z.1, Z.2, fun _ => p, fun a b _ => h a b⟩

/-- **First move.**  A curl is added to the round circle, or removed again, with its label kept.
The circle may have either direction; another label may not appear. -/
theorem isReidemeisterMove_kink :
    (∀ b, (knot (unknotOriented b) 0 (by cases b <;> decide)).IsReidemeisterMove
        (knot kinkOriented 0 (by decide)) ∧
      (knot kinkOriented 0 (by decide)).IsReidemeisterMove
        (knot (unknotOriented b) 0 (by cases b <;> decide))) ∧
      ¬ (knot (unknotOriented true) 0 (by decide)).IsReidemeisterMove
        (knot kinkOriented 1 (by decide)) := by
  decide

/-- A diagram of a knot labelled `p` beside a circle labelled `q` with the direction `b`. -/
def beside (D : PD) (o : D.Orientation) (p q : ℕ) (b : Bool)
    (h : Function.Injective (Sum.elim (fun _ => p) fun _ => q :
      PD.Component { D with loops := 1 } → ℕ)) : Labelled ℕ :=
  ⟨{ D with loops := 1 }, ⟨o.out, o.out_edge, o.out_opp, fun _ => b⟩, _, h⟩

/-- A direction of the circle with two positive curls. -/
def sameCurlsOrientation : sameCurls.Orientation :=
  ⟨twoCrossingUnknotOut, by decide, by decide, fun i => i.elim0⟩

/-- A second curl is added to a circle with one curl, beside another circle.  The circle with the
curls keeps its label, and the other circle keeps its label and its direction. -/
theorem isReidemeisterMove_beside :
    (beside kink kinkOriented.2 0 1 true (by decide)).IsReidemeisterMove
        (beside sameCurls sameCurlsOrientation 0 1 true (by decide)) ∧
      ¬ (beside kink kinkOriented.2 0 1 true (by decide)).IsReidemeisterMove
        (beside sameCurls sameCurlsOrientation 1 0 true (by decide)) ∧
      ¬ (beside kink kinkOriented.2 0 1 true (by decide)).IsReidemeisterMove
        (beside sameCurls sameCurlsOrientation 0 1 false (by decide)) := by
  decide +kernel

/-- Two circles beside each other, labelled `a` and `b`. -/
def apart (a b : Fin 2) (h : Function.Injective (labelOf (D := unlink 2) (fun _ => 0)
    (fun _ => ⟨rfl, rfl⟩) ![a, b])) : Labelled (Fin 2) :=
  ⟨unlink 2, unlinkOrientation 2 fun _ => true, _, h⟩

/-- Two circles that cross twice, labelled `a` and `b`. -/
def crossed (u : Fin 2 → Bool) (a b : Fin 2)
    (h : Function.Injective (circleLabels u a b fun i : Fin 0 => i.elim0)) : Labelled (Fin 2) :=
  ⟨twoCircles u 0, ⟨hopfOrientation.out, hopfOrientation.out_edge, hopfOrientation.out_opp,
    fun i => i.elim0⟩, _, h⟩

/-- **Second move.**  Either of two circles is pushed over the other one, or drawn back again.  A
clasp cannot be drawn apart. -/
theorem isReidemeisterMove_crossed :
    (apart 0 1 (by decide)).IsReidemeisterMove (crossed ![true, false] 0 1 (by decide)) ∧
      (apart 0 1 (by decide)).IsReidemeisterMove (crossed ![true, false] 1 0 (by decide)) ∧
      (crossed ![true, false] 0 1 (by decide)).IsReidemeisterMove (apart 0 1 (by decide)) ∧
      ¬ (apart 0 1 (by decide)).IsReidemeisterMove
        (crossed (fun _ => true) 0 1 (by decide)) := by
  decide +kernel

/-- **Third move.**  A strand is moved across the crossing of two others in a diagram with one
label. -/
theorem flipsTriangle_threeCurls :
    (knot trefoilChangedOriented 0 (by decide)).FlipsTriangle
      (knot threeCurlsOriented 0 (by decide)) :=
  ⟨rfl, ((2 : Fin 3), 1), ((1 : Fin 3), 1), ((0 : Fin 3), 1), by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, Equiv.refl _, fun _ => 0, by decide, by decide,
    by decide⟩

/-- Equivalent diagrams have the same labels. -/
theorem range_label_eq {X Y : Labelled ι} (h : X.ReidemeisterEquivalent Y) :
    Set.range X.label = Set.range Y.label := by
  induction h with
  | rel X Y h =>
    rcases h with ⟨-, e, r, -, -, h⟩ | ⟨(⟨d, -, f, r, -, h⟩ | ⟨d, -, f, r, -, h⟩) |
      (⟨a, b, -, -, -, -, f, r, -, h⟩ | ⟨a, b, -, -, -, -, f, r, -, h⟩) |
      ⟨-, a, b, c, -, -, -, -, -, -, -, e, r, -, -, h⟩ |
      ⟨-, a, b, c, -, -, -, -, -, -, -, e, r, -, -, h⟩, -⟩
    · exact h.1
    · exact h.1
    · exact h.1.symm
    · exact h.1
    · exact h.1.symm
    · exact h.1
    · exact h.1.symm
  | refl X => rfl
  | symm X Y _ ih => exact ih.symm
  | trans X Y Z _ _ ih ih' => exact ih.trans ih'

/-- **A sequence of moves.**  A curl, a bigon and the flip of a triangle turn the round circle into
a triangle with three curls.  It keeps its label all the way. -/
theorem reidemeisterEquivalent_threeCurls :
    (knot (unknotOriented true) 0 (by decide)).ReidemeisterEquivalent
        (knot threeCurlsOriented 0 (by decide)) ∧
      ¬ (knot (unknotOriented true) 0 (by decide)).ReidemeisterEquivalent
        (knot threeCurlsOriented 1 (by decide)) := by
  constructor
  · have h1 : (knot (unknotOriented true) 0 (by decide)).IsReidemeisterMove
        (knot kinkNegOriented 0 (by decide)) := by decide
    have h2 : (knot kinkNegOriented 0 (by decide)).AddsBigon
        (knot trefoilChangedOriented 0 (by decide)) := by decide +kernel
    have h3 : (knot kinkNegOriented 0 (by decide)).IsReidemeisterMove
        (knot trefoilChangedOriented 0 (by decide)) :=
      ⟨Or.inr (Or.inl (Or.inl h2)), fun k => k.elim0⟩
    have h4 : (knot trefoilChangedOriented 0 (by decide)).IsReidemeisterMove
        (knot threeCurlsOriented 0 (by decide)) :=
      ⟨Or.inr (Or.inr (Or.inl flipsTriangle_threeCurls)), fun k => k.elim0⟩
    have step : ∀ {X Y : Labelled ℕ}, X.IsReidemeisterMove Y → X.ReidemeisterEquivalent Y :=
      fun h => Relation.EqvGen.rel _ _ (Or.inr h)
    exact (step h1).trans _ _ _ ((step h3).trans _ _ _ (step h4))
  · intro h
    have h0 : (0 : ℕ) ∈ Set.range (knot (unknotOriented true) 0 (by decide)).label :=
      ⟨unknot.loopComponent (0 : Fin 1), rfl⟩
    rw [range_label_eq h] at h0
    obtain ⟨a, ha⟩ := h0
    exact one_ne_zero ha

end Sanity

end Published.LinkDiagram.Labelled
