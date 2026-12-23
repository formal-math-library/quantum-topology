import Canon.Topology.Knot.Kontsevich.QTangle
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Symmetrization


noncomputable section

open JacobiDiagram (HalfEdge)
open scoped TensorProduct

def TangleSkeleton.linesCircles (p q : ℕ) : TangleSkeleton where
  circles := q
  arcs := p
  top := p
  bottom := p
  ends := (Equiv.prodComm _ _).trans <| (Equiv.boolProdEquivSum _).trans (Equiv.sumComm _ _)

namespace JacobiDiagram

variable {X X' : TangleSkeleton} {Y : Type*}

def IsChordDiagram (D : JacobiDiagram X Y) : Prop :=
  ∀ e ∈ D.ends, ∃ j t, e = .foot j t

theorem IsChordDiagram.restrict {D : JacobiDiagram X Y} (hD : D.IsChordDiagram)
    (S : Finset (HalfEdge X Y)) (h : D.IsUnionOfComponents S) :
    (D.restrict S h).IsChordDiagram :=
  fun e he => hD e (h.1 he)

/-- The four diagrams of a four-term relation: `D₁`, `D₂`, `D₃`, `D₄` are chord diagrams, `D₁` and
`D₂` are the two diagrams of an STU relation (`IsSTU`) of a diagram `S`, and `D₃` and `D₄` those of
an STU relation of a diagram isomorphic to `S`.

Convention: a predicate on four diagrams; their four-term relation is the combination `D₁ - D₂ - D₃ + D₄`, the source's `D_{a+} - D_{a-} + D_{b+} - D_{b-}` up to sign: `D₁ - D₂` and `D₃ - D₄` resolve by STU, at the ends `a` and `b` of `c`, the diagram in which the chord from `x` ends on `c`. -/
def IsFourTerm (D₁ D₂ D₃ D₄ : JacobiDiagram X Y) : Prop :=
  D₁.IsChordDiagram ∧ D₂.IsChordDiagram ∧ D₃.IsChordDiagram ∧ D₄.IsChordDiagram ∧
    ∃ S S', IsIso S S' ∧ IsSTU S D₁ D₂ ∧ IsSTU S' D₃ D₄

def HasIsolatedChord (D : JacobiDiagram X Y) : Prop :=
  ∃ j t t', t < t' ∧ D.pair (.foot j t) = .foot j t' ∧
    ((∀ s, t < s → s < t' → .foot j s ∉ D.ends) ∨
      j.isLeft = true ∧ ∀ s, s < t ∨ t' < s → .foot j s ∉ D.ends)

def HalfEdge.mapComponents (ψ : Fin X.circles ⊕ Fin X.arcs ≃ Fin X'.circles ⊕ Fin X'.arcs) :
    HalfEdge X Y ≃ HalfEdge X' Y where
  toFun e := match e with
    | .inner v k => .inner v k | .leg y n => .leg y n | .foot j t => .foot (ψ j) t
  invFun e := match e with
    | .inner v k => .inner v k | .leg y n => .leg y n | .foot j t => .foot (ψ.symm j) t
  left_inv e := by cases e <;> simp only [Equiv.symm_apply_apply]
  right_inv e := by cases e <;> simp only [Equiv.apply_symm_apply]

def mapComponents (ψ : Fin X.circles ⊕ Fin X.arcs ≃ Fin X'.circles ⊕ Fin X'.arcs)
    (D : JacobiDiagram X Y) : JacobiDiagram X' Y where
  ends := D.ends.map (HalfEdge.mapComponents ψ).toEmbedding
  pair e := HalfEdge.mapComponents ψ (D.pair ((HalfEdge.mapComponents ψ).symm e))
  pair_pair e := by
    simp only [Equiv.symm_apply_apply, D.pair_pair, Equiv.apply_symm_apply]
  pair_eq_self e := by
    rw [← Equiv.eq_symm_apply, D.pair_eq_self, Finset.mem_map_equiv]
  inner_mem v k k' h := by
    rw [Finset.mem_map_equiv] at h ⊢
    exact D.inner_mem v k k' h

/-- The half-edge `e` moved on by `N` places: the number of its trivalent vertex, of its leg or of
its attaching point grows by `N`. -/
def HalfEdge.moveOn (N : ℕ) : HalfEdge X Y → HalfEdge X Y
  | .inner v k => .inner (v + N) k
  | .leg y n => .leg y (n + N)
  | .foot j t => .foot j (t + N)

/-- The diagram `F` is the concatenation `D · E`: its half-edges are those of `D` and, moved on by
some `N` past them, those of `E`, and its edges are the edges of both.  So on every component of the
skeleton the feet of `D` come first, and `F` has no other component of its graph. -/
def IsConcat (D E F : JacobiDiagram X Y) : Prop :=
  ∃ N, (∀ e : HalfEdge X Y, e.moveOn N ∉ D.ends) ∧
    (∀ e : HalfEdge X Y, F.pair (e.moveOn N) = (E.pair e).moveOn N) ∧
    ∀ e : HalfEdge X Y, (∀ e' : HalfEdge X Y, e'.moveOn N ≠ e) → F.pair e = D.pair e

def attachColoured {p : ℕ} (D : JacobiDiagram (.twist 0) (Fin p))
    (τ : ∀ y, Equiv.Perm (D.legIndices y)) :
    HalfEdge (.twist 0) (Fin p) → HalfEdge (TangleSkeleton.linesCircles p 0) Empty
  | .inner v k => .inner v k
  | .leg y n => .foot (.inr y) (if h : n ∈ D.legIndices y then (τ y ⟨n, h⟩).1 else n)
  | .foot c _ => c.elim (fun i => i.elim0) (fun i => i.elim0)

def colouredSymmetrization (R : Type*) [CommRing R] [Algebra ℚ R] (p : ℕ) :
    (JacobiDiagram (.twist 0) (Fin p) →₀ R) →ₗ[R]
      (JacobiDiagram (TangleSkeleton.linesCircles p 0) Empty →₀ R) :=
  Finsupp.linearCombination R fun D => (∏ y, ((D.legIndices y).card.factorial : ℚ))⁻¹ •
    ∑ τ : ∀ y, Equiv.Perm (D.legIndices y), transport R (D.attachColoured τ) D

def symmetrizationMap (R : Type*) [CommRing R] [Algebra ℚ R] (p : ℕ)
    (h : Submodule.span R {r | Relator R true r} ≤
      (Submodule.span R {r | Relator R true r}).comap (colouredSymmetrization R p)) :
    (Submodule.span R ((fun D => (Submodule.Quotient.mk (.single D 1) :
      JacobiSpace R (.twist 0) (Fin p))) '' {D | D.IsBoundaryConnected}) :
        Submodule R (JacobiSpace R (.twist 0) (Fin p))) →ₗ[R]
      JacobiSpace R (TangleSkeleton.linesCircles p 0) Empty :=
  (Submodule.mapQ _ _ (colouredSymmetrization R p) h).domRestrict _

end JacobiDiagram

/-- The `p`-coloured Jacobi diagrams: the Jacobi diagrams without skeleton whose univalent
vertices are legs with a colour in `Fin p`, and in which every component of the graph has a
univalent vertex.

Convention: the skeleton `TangleSkeleton.twist 0` is empty, with no circle and no arc (`twist n` has `n` arcs), so a diagram has no foot and its univalent vertices are its legs, coloured by `0, …, p - 1` in `Fin p` for the source's `1, …, p`; at `p = 0`, outside the source, only the empty diagram remains. -/
abbrev ColouredJacobiDiagram (p : ℕ) : Type :=
  {D : JacobiDiagram (.twist 0) (Fin p) // D.IsBoundaryConnected}

namespace TangleSkeleton

variable (R : Type*) [CommRing R] (X : TangleSkeleton)

/-- A configuration of `n` chords on the skeleton `X`: a pairing of `2 n` distinct feet on the
components of `X`, without trivalent vertices or labelled legs.  It represents a chord diagram of
order `n`; these representatives are the generators of `TangleSkeleton.ChordModule`.

See more: chmutov-duzhin-kontsevich-integral p.2
See more: le-murakami-universal-vk p.3
Convention: the part defined here is the configurations of chords, as representatives; configurations that differ only by a reparametrisation of the components are identified by the relations of the module that these generators span, so that only diagrams survive there. -/
abbrev ChordGenerator (n : ℕ) : Type :=
  {D : JacobiDiagram X Empty // D.IsChordDiagram ∧ D.degree = n}

def chordRelations (n : ℕ) : Submodule R (X.ChordGenerator n →₀ R) :=
  Submodule.span R ({x | ∃ D D' : X.ChordGenerator n, D.1.IsIso D'.1 ∧
      x = .single D 1 - .single D' 1} ∪
    {x | ∃ D : Fin 4 → X.ChordGenerator n, (D 0).1.IsFourTerm (D 1).1 (D 2).1 (D 3).1 ∧
      x = .single (D 0) 1 - .single (D 1) 1 - .single (D 2) 1 + .single (D 3) 1})

abbrev ChordModule (n : ℕ) : Type _ :=
  (X.ChordGenerator n →₀ R) ⧸ chordRelations R X n

abbrev GradedChordModule : Type _ := DirectSum ℕ (ChordModule R X)

abbrev CompletedChordModule : Type _ := ∀ n, ChordModule R X n

def oneTermRelations (n : ℕ) : Submodule R (X.ChordGenerator n →₀ R) :=
  Submodule.span R {x | ∃ D : X.ChordGenerator n, D.1.HasIsolatedChord ∧ x = .single D 1}

abbrev FramingFreeChordModule (n : ℕ) : Type _ :=
  (X.ChordGenerator n →₀ R) ⧸ (chordRelations R X n ⊔ oneTermRelations R X n)

abbrev GradedFramingFreeChordModule : Type _ := DirectSum ℕ (FramingFreeChordModule R X)

abbrev CompletedFramingFreeChordModule : Type _ := ∀ n, FramingFreeChordModule R X n

def closeLineEquiv (p q : ℕ) (i : Fin (p + 1)) :
    Fin (linesCircles (p + 1) q).circles ⊕ Fin (linesCircles (p + 1) q).arcs ≃
      Fin (linesCircles p (q + 1)).circles ⊕ Fin (linesCircles p (q + 1)).arcs :=
  (Equiv.sumCongr (Equiv.refl (Fin q)) ((finSuccEquiv' i).trans
      ((Equiv.optionEquivSumPUnit.{0} (Fin p)).trans (Equiv.sumComm _ _)))).trans <|
    (Equiv.sumAssoc _ _ _).symm.trans <| Equiv.sumCongr ((Equiv.optionEquivSumPUnit.{0}
      (Fin q)).symm.trans (finSuccEquiv' (Fin.last q)).symm) (Equiv.refl (Fin p))

def closeLine (p q : ℕ) (i : Fin (p + 1)) (n : ℕ) :
    ((linesCircles (p + 1) q).ChordGenerator n →₀ R) →ₗ[R]
      ((linesCircles p (q + 1)).ChordGenerator n →₀ R) :=
  Finsupp.lmapDomain R R fun D => ⟨D.1.mapComponents (closeLineEquiv p q i), fun e he => by
    obtain ⟨j, t, h⟩ := D.2.1 _ (Finset.mem_map_equiv.1 he)
    exact ⟨closeLineEquiv p q i j, t, by rw [← Equiv.apply_symm_apply
      (HalfEdge.mapComponents (Y := Empty) (closeLineEquiv p q i)) e, h]; rfl⟩, by
    have hi : ∀ e : HalfEdge (linesCircles (p + 1) q) Empty,
        (HalfEdge.mapComponents (closeLineEquiv p q i) e).isInner = e.isInner := by
      rintro (_ | _ | _) <;> rfl
    simp only [JacobiDiagram.degree, JacobiDiagram.mapComponents, Finset.filter_map,
      Finset.card_map, Function.comp_def, Equiv.coe_toEmbedding, hi]
    exact D.2.2⟩

def closeLineMap (p q : ℕ) (i : Fin (p + 1)) (n : ℕ)
    (h : chordRelations R _ n ≤ (chordRelations R _ n).comap (closeLine R p q i n)) :
    ChordModule R (linesCircles (p + 1) q) n →ₗ[R] ChordModule R (linesCircles p (q + 1)) n :=
  Submodule.mapQ _ _ (closeLine R p q i n) h

def closeLineChordMap (p q : ℕ) (i : Fin (p + 1)) (n : ℕ) :
    ChordModule R (linesCircles (p + 1) q) n →ₗ[R] ChordModule R (linesCircles p (q + 1)) n :=
  closeLineMap R p q i n <| by
    set ψ := closeLineEquiv p q i
    set Φ := HalfEdge.mapComponents (Y := Empty) ψ
    have hΦi : ∀ v k, Φ (.inner v k) = .inner v k := fun _ _ => rfl
    have hΦf : ∀ j t, Φ (.foot j t) = .foot (ψ j) t := fun _ _ => rfl
    have hline : ∀ a, ∃ b, ψ.symm (.inr a) = .inr b := by
      intro a
      rcases h : ψ.symm (.inr a) with c | b
      · exfalso
        have := congrArg ψ h
        rw [Equiv.apply_symm_apply] at this
        nomatch this
      · exact ⟨b, rfl⟩
    have hpair : ∀ (D : JacobiDiagram (linesCircles (p + 1) q) Empty) e,
        (D.mapComponents ψ).pair (Φ e) = Φ (D.pair e) := fun D e => by
      simp only [JacobiDiagram.mapComponents, Φ, Equiv.symm_apply_apply]
    have hmem : ∀ (D : JacobiDiagram (linesCircles (p + 1) q) Empty) e,
        Φ e ∈ (D.mapComponents ψ).ends ↔ e ∈ D.ends := fun D e => by
      simp only [JacobiDiagram.mapComponents, Φ, Finset.mem_map_equiv, Equiv.symm_apply_apply]
    have hrel : ∀ {σ D D'}, JacobiDiagram.IsRelabel σ D D' →
        JacobiDiagram.IsRelabel (Φ.symm.trans (σ.trans Φ)) (D.mapComponents ψ)
          (D'.mapComponents ψ) := fun {σ D D'} h e => by
      obtain ⟨e, rfl⟩ := Φ.surjective e
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hpair]
      rw [h e]
    have hiso : ∀ {D D' : JacobiDiagram (linesCircles (p + 1) q) Empty}, D.IsIso D' →
        (D.mapComponents ψ).IsIso (D'.mapComponents ψ) := by
      rintro D D' ⟨σ, hσ, hv, hl, φ, hφ, hlin, hcyc⟩
      refine ⟨_, hrel hσ, fun v => ?_, fun y => y.elim, fun j => φ (ψ.symm j), fun j t => ?_,
        fun a s t hs ht hst => ?_, fun j s t u hs ht hu hst htu => ?_⟩
      · obtain ⟨w, r, h⟩ := hv v
        exact ⟨w, r, fun k => by simp only [Equiv.trans_apply, ← hΦi, Equiv.symm_apply_apply, h]⟩
      · obtain ⟨j, rfl⟩ := ψ.surjective j
        simp only [Equiv.trans_apply, ← hΦf, Equiv.symm_apply_apply, hφ, Equiv.symm_apply_apply]
      · obtain ⟨b, hb⟩ := hline a
        have e1 : ∀ s, HalfEdge.foot (X := linesCircles p (q + 1)) (Y := Empty) (.inr a) s =
            Φ (.foot (.inr b) s) := fun s => by rw [hΦf, ← hb, Equiv.apply_symm_apply]
        rw [e1, hmem] at hs ht
        show φ (ψ.symm (.inr a)) s < φ (ψ.symm (.inr a)) t
        rw [hb]
        exact hlin b s t hs ht hst
      · obtain ⟨j, rfl⟩ := ψ.surjective j
        rw [← hΦf, hmem] at hs ht hu
        simp only [Equiv.symm_apply_apply]
        exact hcyc j s t u hs ht hu hst htu
    have hstu : ∀ {S T U : JacobiDiagram (linesCircles (p + 1) q) Empty}, S.IsSTU T U →
        (S.mapComponents ψ).IsSTU (T.mapComponents ψ) (U.mapComponents ψ) := by
      rintro S T U ⟨v, j, t, t', htt, hS, hfree, hTU, hT⟩
      refine ⟨v, ψ j, t, t', htt, ?_, fun s h1 h2 => ?_, ?_, fun e => ?_⟩
      · rw [← hΦi, hpair, hS, hΦf]
      · have := hfree s h1 h2
        rw [← hmem, hΦf] at this
        convert this
      · have h2 := Equiv.symm_trans_swap_trans (HalfEdge.foot j t) (HalfEdge.foot j t') Φ
        rw [hΦf, hΦf, Equiv.trans_assoc] at h2
        convert hrel hTU using 1
        convert h2.symm
      · obtain ⟨e, rfl⟩ := Φ.surjective e
        simp only [hpair, hT e, ← hΦi, ← hΦf, Φ.apply_eq_iff_eq, apply_ite Φ]
        convert rfl
    have himg : ∀ D : (linesCircles (p + 1) q).ChordGenerator n,
        ∃ E : (linesCircles p (q + 1)).ChordGenerator n,
          closeLine R p q i n (.single D 1) = .single E 1 ∧ E.1 = D.1.mapComponents ψ :=
      fun D => ⟨_, Finsupp.mapDomain_single, rfl⟩
    choose E hE2 hE1 using himg
    refine Submodule.span_le.2 ?_
    rintro x (⟨D, D', hD, rfl⟩ | ⟨D, hD, rfl⟩)
    · refine Submodule.subset_span (Or.inl ⟨E D, E D', by rw [hE1, hE1]; exact hiso hD, ?_⟩)
      rw [map_sub, hE2, hE2]
    · obtain ⟨-, -, -, -, S, S', hS, hS1, hS2⟩ := hD
      refine Submodule.subset_span (Or.inr ⟨fun k => E (D k), ⟨(E (D 0)).2.1, (E (D 1)).2.1,
        (E (D 2)).2.1, (E (D 3)).2.1, S.mapComponents ψ, S'.mapComponents ψ, hiso hS, ?_, ?_⟩, ?_⟩)
      · rw [hE1, hE1]; exact hstu hS1
      · rw [hE1, hE1]; exact hstu hS2
      · simp only [map_add, map_sub, hE2]

def gradedCloseLineMap (p q : ℕ) (i : Fin (p + 1)) :
    GradedChordModule R (linesCircles (p + 1) q) →ₗ[R]
      GradedChordModule R (linesCircles p (q + 1)) :=
  DirectSum.lmap (closeLineChordMap R p q i)

def completedCloseLineMap (p q : ℕ) (i : Fin (p + 1)) :
    CompletedChordModule R (linesCircles (p + 1) q) →ₗ[R]
      CompletedChordModule R (linesCircles p (q + 1)) :=
  LinearMap.pi fun n => closeLineChordMap R p q i n ∘ₗ LinearMap.proj n

end TangleSkeleton

def LinearChordDiagram.intersectionGraph (D : LinearChordDiagram) :
    SimpleGraph {i // i < D.pair i} where
  Adj a b := a.1 < b.1 ∧ b.1 < D.pair a.1 ∧ D.pair a.1 < D.pair b.1 ∨
    b.1 < a.1 ∧ a.1 < D.pair b.1 ∧ D.pair b.1 < D.pair a.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact lt_irrefl _ h.1⟩

namespace ReducedChordDiagramAlgebra

variable (R : Type*) [CommRing R]

def mk (D : LinearChordDiagram) : ReducedChordDiagramAlgebra R :=
  RingQuot.mkAlgHom R (LinearChordDiagram.reducedRel R) (MonoidAlgebra.of R LinearChordDiagram D)

/-- The subspace `A^M` of the algebra `A` of chord diagrams: it is spanned by the classes of those
diagrams for which the intersection graph alone determines the class in `A`.  In the quotient
`A / A^M`, the space of chord diagrams distinguishing mutants, such a class is zero, the class of
the empty diagram included; what is left are the classes that the intersection graph does not
determine, the first of them with eleven chords. -/
def intersectionDetermined : Submodule R (ReducedChordDiagramAlgebra R) :=
  Submodule.span R {x | ∃ D : LinearChordDiagram, x = mk R D ∧
    ∀ E : LinearChordDiagram, Nonempty (D.intersectionGraph ≃g E.intersectionGraph) →
      mk R E = mk R D}

abbrev MutantQuotient : Type _ := ReducedChordDiagramAlgebra R ⧸ intersectionDetermined R

end ReducedChordDiagramAlgebra
