import Canon.LanglandsStatement.HeckeActionOperad.Composition
import Canon.SatakeTheory.DisjointLocus
import Canon.SatakeTheory.DisjointLocus.Witnesses.LocusLoops
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.LanglandsTheory.HalfTwist.FreeNegation
import Canon.Lemmas.LanglandsStatement.DetRatioTrivialGroup
import Canon.Lemmas.LanglandsStatement.TwoPointSheaves
import Canon.Lemmas.SatakeTheory.GlobalPoints
import Canon.Lemmas.SatakeTheory.LinePoints

/-!
# Tests for the disjoint locus of several colours

Where two colours have acted on the module, or have been convolved, a chain is over the disjoint
locus exactly when the two tuples of points are in the source's open locus of pairs of tuples.  On
the projective line the coordinates of the one then differ from those of the other by units, while
two points that come from one colour may meet.  Over the colour with the two colours as its clusters
nothing is excluded.

Restricting a family restricts its sections.  This loses nothing where nothing is excluded, and on
the projective line different half-twisted sheaves can have the same restriction.  On a restriction
the loops that change the signs of roots act by negation, so the structure sheaf of the locus is not
one.  For a group without Lie algebra there is a half-twisted sheaf over two convolved colours on
the projective line whose restriction is free of rank one at a point over the locus.
-/

noncomputable section

namespace SatakeTheory.DisjointLocusSanity

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsTheory LanglandsTheory.ColourChains GlobalPoints

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio @χ} {P : HeckeActionOperad.{u + 1}}

/-- Two tuples of points are a point of the source's open locus of pairs of tuples. -/
def IsDisjointPair {S : Over (Spec (CommRingCat.of k))} {I J : Type} (x : I → (S ⟶ X))
    (y : J → (S ⟶ X)) : Prop :=
  ∃ q : (disjointMarkedPoints X I J).obj (op S), q.1 = (x, y)

/-- At a chain `c`, and a map `f` from the colours to its output, the locus is given by `q`. -/
def IsLocusAt (c : HeckeChain @χ hχ) (f : P ⟶ ((HeckeChain.toBase @χ hχ).obj c).1.tgt)
    (q : Prop) : Prop :=
  (AreColoursDisjoint c f ↔ q) ∧ ∀ v : (underPoints @χ hχ P) _⦋0⦌, underPoints.chain v = c →
    HEq (underPoints.operation v).tgt.hom f → (v ∈ (disjointLocus @χ hχ P).obj _ ↔ q)

/-! ## The condition for two colours -/

/-- The colours of a point are those of its operation. -/
theorem colours_eq {v : (underPoints @χ hχ P) _⦋0⦌}
    {f : P ⟶ ((HeckeChain.toBase @χ hχ).obj (underPoints.chain v)).1.tgt}
    (h : HEq (underPoints.operation v).tgt.hom f) : underPoints.colours v = f := by
  have key : ∀ {Y Z : HeckeActionOperad.{u + 1}} (g : P ⟶ Y) (g' : P ⟶ Z) (e : Y = Z),
      HEq g g' → g ≫ eqToHom e = g' := by
    rintro Y _ g g' rfl h
    exact (Category.comp_id _).trans (eq_of_heq h)
  exact key _ _ _ h

/-- A point is over the locus when its chain is, for the map from the colours to the output. -/
theorem isLocusAt {c : HeckeChain @χ hχ} {f : P ⟶ ((HeckeChain.toBase @χ hχ).obj c).1.tgt}
    {q : Prop} (h : AreColoursDisjoint c f ↔ q) : IsLocusAt c f q := by
  refine ⟨h, fun v hc hf => Iff.trans ?_ h⟩
  subst hc
  rw [← colours_eq hf]
  exact vertex_mem_fullSubcomplex_iff _

omit [IsProper X.hom] in
/-- Two points of `X` are off the graphs of each other in either order. -/
theorem liesOffGraphs_symm {S : Over (Spec (CommRingCat.of k))} {x y : S ⟶ X}
    (h : LiesOffGraphs (fun _ : PUnit.{1} => x.left) (𝟙 _) y.left) :
    LiesOffGraphs (fun _ : PUnit.{1} => y.left) (𝟙 _) x.left := fun t _ e => h t PUnit.unit (by
  rw [Category.id_comp] at e ⊢
  exact e.symm)

/-- Two colours have disjoint points when their tuples form a point of the source's open locus of
pairs of tuples. -/
theorem isLocusAt_pair {n m : ℕ} {c : HeckeChain @χ hχ}
    {f : pairObject n m ⟶ ((HeckeChain.toBase @χ hχ).obj c).1.tgt}
    {x : Fin (n + 1) → (testScheme ((HeckeChain.toBase @χ hχ).obj c).2 ⟶ X)}
    {y : Fin (m + 1) → (testScheme ((HeckeChain.toBase @χ hχ).obj c).2 ⟶ X)}
    (hx : pointsFrom (0 : Fin 2) c f = Set.range x)
    (hy : pointsFrom (1 : Fin 2) c f = Set.range y) :
    IsLocusAt c f (IsDisjointPair x y) := by
  refine isLocusAt ⟨?_, ?_⟩
  · exact fun h => ⟨⟨(x, y), fun j t i => h (0 : Fin 2) (1 : Fin 2) Fin.zero_ne_one _
      (hx ▸ ⟨i, rfl⟩) _ (hy ▸ ⟨j, rfl⟩) t PUnit.unit⟩, rfl⟩
  · rintro ⟨⟨q, hq⟩, rfl⟩
    have key : ∀ i j, LiesOffGraphs (fun _ : PUnit.{1} => (x i).left) (𝟙 _) (y j).left :=
      fun i j t _ => hq j t i
    intro (a : Fin 2) (b : Fin 2) hab p hp q hq
    match a, b with
    | 0, 0 => exact absurd rfl hab
    | 1, 1 => exact absurd rfl hab
    | 0, 1 =>
      obtain ⟨i, rfl⟩ := hx ▸ hp
      obtain ⟨j, rfl⟩ := hy ▸ hq
      exact key i j
    | 1, 0 =>
      obtain ⟨j, rfl⟩ := hy ▸ hp
      obtain ⟨i, rfl⟩ := hx ▸ hq
      exact liesOffGraphs_symm (key i j)

/-- At the module the points of a colour are those of the labels where it acts. -/
theorem pointsFrom_module (A : RootedGlobalChain.{u, u + 1} L) (f : P ⟶ A.chain.operation.tgt)
    {a : Fin P.points.index.card} {l : (P.points.colour a).Label → Fin A.chain.operation.tgt.size}
    (h : f.act a = some l) :
    pointsFrom (χ := @χ) (hχ := hχ) a (.left A) f = Set.range fun i => A.chain.points (l i) := by
  refine Set.ext fun x => ⟨?_, fun ⟨i, hi⟩ => ⟨l, i, h, hi⟩⟩
  rintro ⟨l', i, h', hi⟩
  obtain rfl := Option.some_injective _ (h.symm.trans h')
  exact ⟨i, hi⟩

/-- Where two colours have acted on the module the condition is on the points at which they did. -/
theorem isLocusAt_module {n m : ℕ} (A : RootedGlobalChain.{u, u + 1} L)
    (f : pairObject n m ⟶ A.chain.operation.tgt) {l : Fin (n + 1) → Fin A.chain.operation.tgt.size}
    {l' : Fin (m + 1) → Fin A.chain.operation.tgt.size} (h : f.act (0 : Fin 2) = some l)
    (h' : f.act (1 : Fin 2) = some l') :
    IsLocusAt (χ := @χ) (hχ := hχ) (.left A) f
      (IsDisjointPair (fun i => A.chain.points (l i)) fun j => A.chain.points (l' j)) :=
  isLocusAt_pair (pointsFrom_module A f h) (pointsFrom_module A f h')

/-- The points of a chain at the images of the labels of a colour that goes to its output. -/
def imagePoints (B : RootedColourChain.{u, u + 1} k H X) (f : P ⟶ B.operation.tgt)
    {a : Fin P.points.index.card} (h : f.points.index a = some B.operation.root)
    (i : (P.points.colour a).Label) : testScheme B.point.chain.algebra ⟶ X :=
  B.point.chain.points (B.colourChain.label (f.points.label a B.operation.root h i))

/-- At a colour the points of a colour that goes there are those of the images of its labels. -/
theorem pointsFrom_colour (B : RootedColourChain.{u, u + 1} k H X) (f : P ⟶ B.operation.tgt)
    {a : Fin P.points.index.card} (h : f.points.index a = some B.operation.root) :
    pointsFrom (χ := @χ) (hχ := hχ) a (.right (.inl B)) f = Set.range (imagePoints B f h) :=
  Set.ext fun _ => ⟨fun ⟨_, hi⟩ => hi, fun hi => ⟨h, hi⟩⟩

/-- Where two colours have been convolved the condition is on the points of both. -/
theorem isLocusAt_colour {n m : ℕ} (B : RootedColourChain.{u, u + 1} k H X)
    (f : pairObject n m ⟶ B.operation.tgt) (h : f.points.index (0 : Fin 2) = some B.operation.root)
    (h' : f.points.index (1 : Fin 2) = some B.operation.root) :
    IsLocusAt (χ := @χ) (hχ := hχ) (.right (.inl B)) f
      (IsDisjointPair (imagePoints B f h) (imagePoints B f h')) :=
  isLocusAt_pair (pointsFrom_colour B f h) (pointsFrom_colour B f h')

omit [Algebra.FiniteType k H] in
/-- The points of labels in different clusters of a colour have disjoint graphs. -/
theorem liesOffGraphs_label (C : ColourChain.{u, u + 1} X (hopfGroup k H))
    {i j : FactorisationOperation.Label (ColourOperation.toFactorisation.obj C.operation)}
    (h : ¬ (FactorisationOperation.colour
      (ColourOperation.toFactorisation.obj C.operation)).cluster i j) :
    LiesOffGraphs (fun _ : PUnit.{1} => (C.chain.points (C.label i)).left) (𝟙 _)
      (C.chain.points (C.label j)).left := by
  obtain ⟨τ, ⟨op, R, x, hx, t, r, r₁, r₂⟩, e⟩ := C
  dsimp only at e
  subst e
  exact hx i j h

/-- The labels of the two colours are in different clusters. -/
theorem clusters_ne {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1)) :
    ¬ (disjointColour.{u + 1} n m).cluster (leftLabel n m i) (rightLabel n m j) := fun h => by
  have h : decide (i.val < n + 1) = decide (n + 1 + j.val < n + 1) := h
  rw [decide_eq_true i.isLt, decide_eq_false (by omega)] at h
  exact nomatch h

/-- Where the two colours are the two clusters of one nothing is excluded. -/
theorem isLocusAt_exterior {n m : ℕ} (c : HeckeChain @χ hχ)
    (h : disjointObject n m = ((HeckeChain.toBase @χ hχ).obj c).1.tgt) :
    IsLocusAt c (exteriorMap n m ≫ eqToHom h) True := by
  refine isLocusAt (iff_true_intro ?_)
  match c, h with
  | .left A, h =>
    rintro a b - x ⟨l, i, hl, -⟩
    have key : ∀ {T : HeckeActionOperad.{u + 1}} (e : disjointObject n m = T),
        (exteriorMap n m ≫ eqToHom e).act a = none := by
      rintro _ rfl
      rw [eqToHom_refl, Category.comp_id]
      rfl
    exact nomatch (key h).symm.trans hl
  | .right (.inl B), h =>
    obtain ⟨⟨s, t, g, r⟩, c, e⟩ := B
    obtain rfl : disjointObject n m = t := h
    let B : RootedColourChain.{u, u + 1} k H X := ⟨⟨s, disjointObject n m, g, r⟩, c, e⟩
    refine (congrArg (AreColoursDisjoint (χ := @χ) (hχ := hχ) (.right (.inl B)))
      (Category.comp_id (exteriorMap n m))).mpr ?_
    intro (a : Fin 2) (b : Fin 2) hab p ⟨_, i, hi⟩ q ⟨_, j, hj⟩
    subst hi hj
    refine liesOffGraphs_label B.colourChain fun hc => ?_
    match a, b with
    | 0, 0 => exact absurd rfl hab
    | 1, 1 => exact absurd rfl hab
    | 0, 1 => exact clusters_ne.{u} i j hc
    | 1, 0 => exact clusters_ne.{u} j i hc.symm
  | .right (.inr _), _ => exact fun _ _ _ _ hx => hx.elim

/-! ## Points over the operations under a tuple of colours -/

/-- Every chain over the reduced components of a dg algebra is the chain of a point over this
algebra, over every operation under the colours with the same image. -/
theorem exists_point_over (ρ : UnderOperation P) (R : (DGAlgebra k) _⦋0⦌) (c : HeckeChain @χ hχ)
    (h₁ : ((HeckeChain.toBase @χ hχ).obj c).1 = (operationImage _ _).obj ρ)
    (h₂ : ((HeckeChain.toBase @χ hχ).obj c).2 = reducedComponents R) :
    ∃ v : (underPoints @χ hχ P) _⦋0⦌,
      underPoints.chain v = c ∧ underPoints.operation v = ρ ∧
        (pullback.snd _ (toAnimated k)).app _
          ((pullback.snd _ (globalOperations @χ hχ)).app _ v) = R := by
  obtain ⟨y, hy, hc, hR⟩ := exists_dgPoint R c h₂
  have e : SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ρ) ≫
      nerveMap (operationImage (Under.forget P) HeckeActionOperad.toFinPtd) =
        y ≫ globalOperations @χ hχ := by
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (Eq.trans ?_ hy.symm)
    exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ h₁.symm)
  refine ⟨SSet.yonedaEquiv (pullback.lift _ _ e), ?_, ?_, ?_⟩
  · exact congrArg ComposableArrows.left ((congrArg SSet.yonedaEquiv
      ((pullback.lift_snd_assoc _ _ e _).trans hc)).trans (Equiv.apply_symm_apply _ _))
  · exact congrArg ComposableArrows.left ((congrArg SSet.yonedaEquiv
      (pullback.lift_fst _ _ e)).trans (Equiv.apply_symm_apply _ _))
  · exact (congrArg SSet.yonedaEquiv ((pullback.lift_snd_assoc _ _ e _).trans hR)).trans
      (Equiv.apply_symm_apply _ _)

/-- Every chain over the reduced components of a dg algebra is the chain of a point, over every
operation under the colours with the same image. -/
theorem exists_point (ρ : UnderOperation P) (R : (DGAlgebra k) _⦋0⦌) (c : HeckeChain @χ hχ)
    (h₁ : ((HeckeChain.toBase @χ hχ).obj c).1 = (operationImage _ _).obj ρ)
    (h₂ : ((HeckeChain.toBase @χ hχ).obj c).2 = reducedComponents R) :
    ∃ v : (underPoints @χ hχ P) _⦋0⦌,
      underPoints.chain v = c ∧ underPoints.operation v = ρ :=
  (exists_point_over ρ R c h₁ h₂).imp fun _ h => ⟨h.1, h.2.1⟩

/-- Two colours act on the module without labels. -/
abbrev pairActs (n m : ℕ) : ModuleOperation.{u + 1} :=
  ⟨pairObject n m, moduleObject _, convolveMap n m ≫ heckeMap (n + m + 1)⟩

/-- The same as an operation under these colours. -/
def bothAct (n m : ℕ) : UnderOperation.{u} (pairObject n m) where
  src := Under.mk (𝟙 _)
  tgt := Under.mk (pairActs n m).hom
  hom := Under.homMk (pairActs n m).hom (Category.id_comp _)
  root := (0 : Fin 1)

/-- Every tuple of points occurs where both colours act, and over the disjoint locus exactly when
it is in the source's open locus. -/
theorem exists_tuple_iff (n m : ℕ) (R : (DGAlgebra k) _⦋0⦌)
    [Subsingleton (CommRing.Pic (reducedComponents R))]
    (x : Fin (n + m + 1 + 1) → (testScheme (reducedComponents R) ⟶ X)) :
    ∃ (v : (underPoints @χ hχ (pairObject n m)) _⦋0⦌) (A : RootedGlobalChain.{u, u + 1} L)
      (T : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (reducedComponents R))),
      underPoints.operation v = bothAct n m ∧ underPoints.chain v = .left A ∧
      A.chain = constantChain (pairActs n m) x T ∧
      (v ∈ (disjointLocus @χ hχ (pairObject n m)).obj _ ↔
        IsDisjointPair (fun i => x (leftLabel n m i)) fun j => x (rightLabel n m j)) := by
  obtain ⟨⟨_, r, i, q, hq⟩, T, rfl⟩ := exists_chain L (pairActs n m) x
  let A : RootedGlobalChain.{u, u + 1} L := ⟨_, r, i, q, hq⟩
  obtain ⟨v, hv, hρ⟩ := exists_point (χ := @χ) (hχ := hχ) (bothAct n m) R (.left A) rfl rfl
  refine ⟨v, A, T, hρ, hv, rfl, (isLocusAt_module A (pairActs n m).hom ?_ ?_).2 v hv (hρ ▸ HEq.rfl)⟩
  · exact compAct_of_index (convolveMap n m) (heckeMap _) (a := (0 : Fin 2)) (b := (0 : Fin 1)) rfl
  · exact compAct_of_index (convolveMap n m) (heckeMap _) (a := (1 : Fin 2)) (b := (0 : Fin 1)) rfl

/-! ## Restriction -/

section Restriction

variable [CharZero k]

/-- They lie over the operators. -/
def allSheaves.proj (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio @χ) :
    allSheaves @χ hχ ⟶ nerve HeckeActionOperad.{u + 1} :=
  correspondenceFamily.proj _ _ _

/-- A simplex of a family on correspondences is the section `s` over the chain `σ`. -/
def IsSection {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {B E W : SSet.{u + 1}}
    {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{u + 1}} {n : ℕ}
    (x : (correspondenceFamily ω β p) _⦋n⦌) (σ : ComposableArrows O n) (s : partPoints ω σ ⟶ E) :
    Prop :=
  ∃ hs, x = ⟨σ, s, hs⟩

/-- A sheaf over the locus is the restriction of a sheaf of the family `f`. -/
def IsRestriction {Z : SSet.{u + 1}} (f : Z ⟶ globalAutomorphicFamily @χ hχ)
    {σ : ComposableArrows (Under P) 0}
    (s : partPoints (disjointLocus.toOperation @χ hχ P) σ ⟶ moduleFamily k) : Prop :=
  ∃ N, IsSection ((disjointRestriction @χ hχ P f).hom.left.app (op ⦋0⦌) N) σ s

/-- The dg algebras of the points of the locus over the parts of a tuple. -/
abbrev locusAlgebra (σ : ComposableArrows (Under P) 0) :
    partPoints (disjointLocus.toOperation @χ hχ P) σ ⟶ DGAlgebra k :=
  pullback.snd _ _ ≫ disjointLocus.toPoint @χ hχ P ≫ pullback.snd _ _

section Values

variable {Z : SSet.{u + 1}} (f : Z ⟶ globalAutomorphicFamily @χ hχ) {n : ℕ}
  (M : (pullback (f ≫ globalAutomorphicFamily.proj @χ hχ) (nerveMap (Under.forget P)) :
    SSet.{u + 1}) _⦋n⦌)

/-- **Restriction**: a sheaf on the global spaces is a section over their points, and it goes to its
restriction to the points over the disjoint locus. -/
theorem disjointRestriction_app {s} (h : IsSection (sheaf f M) (operators f M ⋙ Under.forget P) s) :
    IsSection (ω := disjointLocus.toOperation @χ hχ P)
      ((disjointRestriction @χ hχ P f).hom.left.app _ M) (operators f M) (locusPoints _ ≫ s) := by
  obtain ⟨hs, h⟩ := h
  have w : (pullback.fst _ _ ≫ f ≫ (globalAutomorphicFamily @χ hχ).ι) ≫ allSheaves.proj @χ hχ =
      pullback.snd (f ≫ globalAutomorphicFamily.proj @χ hχ) (nerveMap (Under.forget P)) ≫
        nerveMap (Under.forget P) :=
    (Category.assoc _ _ _).trans pullback.condition
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ w) (op ⦋n⦌)) M
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ w) (op ⦋n⦌)) M
  exact ⟨_, restrictFamily_app (moduleFamilyProj k) _ (disjointLocus.toPoint_operations @χ hχ P) rfl
    ((pullback.lift _ _ w).app _ M) hs (e₁.trans h) e₂⟩

end Values

/-- A half-twisted sheaf over a tuple under `P` is a section over its points, and restricts to this
section over the points of the locus. -/
theorem exists_isSection {σ : ComposableArrows (Under P) 0}
    {s : partPoints (globalOperations @χ hχ) (σ ⋙ Under.forget P) ⟶ moduleFamily k}
    (h : IsHalfTwistedSection s) :
    ∃ M : (sheavesUnder @χ hχ P) _⦋0⦌, IsSection (sheaf _ M) (σ ⋙ Under.forget P) s ∧
      IsSection ((disjointRestriction @χ hχ P (𝟙 _)).hom.left.app _ M) σ (locusPoints σ ≫ s) := by
  obtain ⟨hs, h⟩ := h
  obtain ⟨M, rfl, hM⟩ := exists_sheaf_eq (f := 𝟙 (globalAutomorphicFamily @χ hχ : SSet.{u + 1}))
    (z := ⟨_, h⟩) (σ := σ) rfl
  exact ⟨M, ⟨hs, hM⟩, disjointRestriction_app _ M ⟨hs, hM⟩⟩

/-- Each restriction is that of a half-twisted sheaf. -/
theorem exists_eq_of_isRestriction {Z : SSet.{u + 1}} {f : Z ⟶ globalAutomorphicFamily @χ hχ}
    {σ : ComposableArrows (Under P) 0}
    {s : partPoints (disjointLocus.toOperation @χ hχ P) σ ⟶ moduleFamily k}
    (h : IsRestriction f s) :
    ∃ t : partPoints (globalOperations @χ hχ) (σ ⋙ Under.forget P) ⟶ moduleFamily k,
      IsHalfTwistedSection t ∧ s = locusPoints σ ≫ t := by
  obtain ⟨N, hs, e⟩ := h
  obtain ⟨t, ht, h⟩ : ∃ t ht, sheaf f N = ⟨operators f N ⋙ Under.forget P, t, ht⟩ := by
    have key : ∀ (x : (allSheaves @χ hχ) _⦋0⦌) (τ : ComposableArrows HeckeActionOperad.{u + 1} 0),
        x.1 = τ → ∃ t ht, x = ⟨τ, t, ht⟩ := by
      rintro ⟨_, t, ht⟩ _ rfl
      exact ⟨t, ht, rfl⟩
    have e' := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := f ≫ globalAutomorphicFamily.proj @χ hχ) (g := nerveMap (Under.forget P))) (op ⦋0⦌)) N
    exact key _ _ e'
  have hm : sheaf f N ∈ (globalAutomorphicFamily @χ hχ).obj _ := Subtype.prop _
  obtain ⟨_, e'⟩ := disjointRestriction_app f N ⟨ht, h⟩
  obtain rfl : operators f N = σ := congrArg Sigma.fst (e'.symm.trans e)
  exact ⟨t, ⟨ht, h ▸ hm⟩,
    congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 (e.symm.trans e')).2)⟩

omit [CharZero k] in
/-- With at most one colour nothing is excluded. -/
theorem disjointLocus_eq_top [Subsingleton (Fin P.points.index.card)] :
    disjointLocus @χ hχ P = ⊤ :=
  top_unique fun _ _ _ _ a b hab => absurd (Subsingleton.elim a b) hab

omit [CharZero k] in
/-- The points over the locus are those of the global spaces, if nothing is excluded. -/
theorem isPullback_toPoint (h : disjointLocus @χ hχ P = ⊤) :
    IsPullback (disjointLocus.toOperation @χ hχ P) (disjointLocus.toPoint @χ hχ P)
      (nerveMap (operationImage (Under.forget P) HeckeActionOperad.toFinPtd))
      (globalOperations @χ hχ) := by
  have : IsIso (disjointLocus @χ hχ P).ι := by
    rw [h]
    infer_instance
  exact (IsPullback.of_hasPullback _ _).of_iso (asIso (disjointLocus @χ hχ P).ι).symm (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

/-- **Where nothing is excluded nothing is lost**: the sheaves over the disjoint locus are then all
sheaves on the global spaces, and the sheaves of a family are restricted to themselves. -/
theorem exists_isIso_restriction (h : disjointLocus @χ hχ P = ⊤) :
    ∃ ρ : pullback (allSheaves.proj @χ hχ) (nerveMap (Under.forget P)) ⟶ disjointFamily @χ hχ P,
      IsIso ρ ∧ ∀ {Z : SSet.{u + 1}} (f : Z ⟶ globalAutomorphicFamily @χ hχ),
        ∃ ℓ, ℓ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ f ≫ (globalAutomorphicFamily @χ hχ).ι ∧
          ℓ ≫ pullback.snd _ _ = pullback.snd _ _ ∧
            (disjointRestriction @χ hχ P f).hom.left = ℓ ≫ ρ :=
  ⟨_, isIso_restrictFamily _ _ _ rfl (isPullback_toPoint h), fun f => ⟨pullback.lift
    (pullback.fst _ _ ≫ f ≫ (globalAutomorphicFamily @χ hχ).ι) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans pullback.condition), pullback.lift_fst _ _ _,
        pullback.lift_snd _ _ _, rfl⟩⟩

/-- **The half twist**: on a restriction to the locus a loop that changes the signs of roots acts by
negation. -/
theorem isNegationEdge_of_isRestriction {Z : SSet.{u + 1}} {f : Z ⟶ globalAutomorphicFamily @χ hχ}
    {σ : ComposableArrows (Under P) 0}
    {s : partPoints (disjointLocus.toOperation @χ hχ P) σ ⟶ moduleFamily k}
    (h : IsRestriction f s) {e : (partPoints (disjointLocus.toOperation @χ hχ P) σ) _⦋1⦌}
    (he : IsGlobalNegationLoop @χ hχ ((disjointLocus.toPoint @χ hχ P).app _
      ((pullback.snd _ (disjointLocus.toOperation @χ hχ P)).app _ e))) :
    Prestack.IsNegationEdge
      ((locusAlgebra σ).app _ ((partPoints (disjointLocus.toOperation @χ hχ P) σ).δ 1 e))
      (s.app _ ((partPoints (disjointLocus.toOperation @χ hχ P) σ).δ 1 e)) (s.app _ e) := by
  obtain ⟨t, ⟨_, ht⟩, rfl⟩ := exists_eq_of_isRestriction h
  have hp := partPointsImage_snd _ (disjointLocus.toPoint_operations @χ hχ P) σ
  have key := ((vertex_mem_fullSubcomplex_iff _).1 ht).1 ((locusPoints σ).app _ e)
    (subOperation_edge_eq _)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hp (op ⦋1⦌)) e).symm ▸ he)
  have hδ := SSet.δ_naturality_apply (locusPoints σ) 1 e
  dsimp only at key
  rw [← hδ] at key
  have ha := ConcreteCategory.congr_hom (NatTrans.congr_app (((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ pullback.snd _ (toAnimated k)) hp)).trans (Category.assoc _ _ _)) (op ⦋0⦌))
      ((partPoints (disjointLocus.toOperation @χ hχ P) σ).δ 1 e)
  exact (congrArg (Prestack.IsNegationEdge · _ _) ha).mp key

/-- The structure sheaf of the locus over a tuple. -/
def structureSheaf (σ : ComposableArrows (Under P) 0) : (disjointFamily @χ hχ P) _⦋0⦌ :=
  ⟨σ, locusAlgebra σ ≫ unitSection k, by
    refine ⟨?_, fun e _ => isCoCartesianEdge_unitSection _⟩
    rw [Category.assoc, moduleFamilyProj, comp_lift, unitSection_algebra, unitSection_toNFin,
      comp_lift, Category.comp_id, partPoints.base]
    refine congrArg (lift _) ?_
    rw [SSet.comp_const, RepresentationFamilyFixtures.toFinPtd_vertex]
    ext d x
    rfl⟩

/-- **Not every sheaf is a restriction**: the structure sheaf of the locus is none, if there is a
chain on the curve over the locus and over the ground field. -/
theorem structureSheaf_ne {v : (underPoints @χ hχ P) _⦋0⦌}
    (h : v ∈ (disjointLocus @χ hχ P).obj _) {A : RootedGlobalChain.{u, u + 1} L}
    (hv : underPoints.chain v = .left A) {Q : Under P}
    {r : Fin ((Under.forget P ⋙ HeckeActionOperad.toFinPtd).obj Q).card}
    (hρ : underPoints.operation v = ⟨Q, Q, 𝟙 Q, r⟩)
    (hR : (pullback.snd _ (toAnimated k)).app _ ((pullback.snd _ (globalOperations @χ hχ)).app _ v) =
      algebraVertex (groundSemifree k))
    {Z : SSet.{u + 1}} (f : Z ⟶ globalAutomorphicFamily @χ hχ) (M) :
    (disjointRestriction @χ hχ P f).hom.left.app (op ⦋0⦌) M ≠
      structureSheaf (ComposableArrows.mk₀ Q) := by
  intro hM
  obtain ⟨ε, hδ, h₁, h₂⟩ := exists_loop h hv
  let σ : ComposableArrows (Under P) 0 := ComposableArrows.mk₀ Q
  let N := nerve (SubOperation (Under.forget P ⋙ HeckeActionOperad.toFinPtd) σ)
  let part : N _⦋0⦌ := ComposableArrows.mk₀ ⟨0, 0, 0, le_rfl, le_rfl, r⟩
  obtain ⟨e, e₁, e₂⟩ := exists_pullback_app (r₁ := nerveMap (SubOperation.toOperation σ))
    (r₂ := disjointLocus.toOperation @χ hχ P) (n := 1) (N.σ 0 part) ε
    ((SSet.σ_naturality_apply (nerveMap (SubOperation.toOperation σ)) 0 part).trans
      ((congrArg ((nerve (UnderOperation P)).σ 0) (ComposableArrows.ext₀ hρ.symm)).trans h₁.symm))
  let a := pullback.snd (nerveMap (SubOperation.toOperation σ))
    (disjointLocus.toOperation @χ hχ P) ≫ disjointLocus.toPoint @χ hχ P ≫
      pullback.snd _ (toAnimated k)
  let R : (DGAlgebra k) _⦋0⦌ := algebraVertex (groundSemifree k)
  have ha : a.app _ e = (DGAlgebra k).σ 0 R := by
    refine (congrArg ((disjointLocus.toPoint @χ hχ P ≫ pullback.snd _ (toAnimated k)).app _)
      e₂).trans (h₂.2.1.trans (congrArg ((DGAlgebra k).σ 0) ?_))
    refine (SSet.δ_naturality_apply (disjointLocus.toPoint @χ hχ P ≫ pullback.snd _ (toAnimated k))
      1 ε).symm.trans (Eq.trans ?_ hR)
    exact congrArg ((disjointLocus.toPoint @χ hχ P ≫ pullback.snd _ (toAnimated k)).app _) hδ
  have ha' : a.app _ ((partPoints (disjointLocus.toOperation @χ hχ P) σ).δ 1 e) = R :=
    (SSet.δ_naturality_apply a 1 e).trans ((congrArg ((DGAlgebra k).δ 1) ha).trans
      (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) R))
  have key : Prestack.IsNegationEdge
      (a.app _ ((partPoints (disjointLocus.toOperation @χ hχ P) σ).δ 1 e))
      ((unitSection k).app _ (a.app _ ((partPoints (disjointLocus.toOperation @χ hχ P) σ).δ 1 e)))
      ((unitSection k).app _ (a.app _ e)) :=
    isNegationEdge_of_isRestriction ⟨M, _, hM⟩ (e := e) (e₂ ▸ h₂)
  rw [ha', ha, SSet.σ_naturality_apply, unitSection_algebraVertex] at key
  exact not_isNegationEdge_free k key

end Restriction

/-! ## The projective line -/

/-- On the projective line two tuples are disjoint when the coordinates of the one differ from those
of the other by units. -/
theorem isDisjointPair_point {R : CommAlgCat.{u} k} {I J : Type} (c : I → R) (d : J → R) :
    IsDisjointPair (fun i => LinePoints.point (c i)) (fun j => LinePoints.point (d j)) ↔
      ∀ i j, IsUnit (d j - c i) := by
  refine ⟨?_, fun hu => ⟨⟨_, fun j t i => ?_⟩, rfl⟩⟩
  · rintro ⟨⟨q, hq⟩, rfl⟩ i j
    exact (LinePoints.liesOffGraphs_iff _ _).1 fun t _ => hq j t i
  · exact (LinePoints.liesOffGraphs_iff _ _).2 (hu i j) t PUnit.unit

/-- On the projective line a pair of tuples is in the locus exactly when the coordinates of the
first differ from those of the second by units; two coordinates of one tuple may agree. -/
theorem exists_line_iff {L : StackLine (bunStack (projectiveLine k) (hopfGroup k H))}
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio @χ} (n m : ℕ) (R : (DGAlgebra k) _⦋0⦌)
    [Subsingleton (CommRing.Pic (reducedComponents R))]
    (c : Fin (n + m + 1 + 1) → reducedComponents R) :
    ∃ (v : (underPoints @χ hχ (pairObject n m)) _⦋0⦌) (A : RootedGlobalChain.{u, u + 1} L)
      (T : SchemeTorsor (hopfGroup k H) (projectiveLine k ⊗ testScheme (reducedComponents R))),
      underPoints.operation v = bothAct n m ∧ underPoints.chain v = .left A ∧
      A.chain = constantChain (pairActs n m) (fun i => LinePoints.point (c i)) T ∧
      (v ∈ (disjointLocus @χ hχ (pairObject n m)).obj _ ↔
        ∀ i j, IsUnit (c (rightLabel n m j) - c (leftLabel n m i))) := by
  obtain ⟨v, A, T, hρ, hv, hA, h⟩ := exists_tuple_iff (χ := @χ) (hχ := hχ) n m R
    fun i => LinePoints.point (c i)
  exact ⟨v, A, T, hρ, hv, hA, h.trans (isDisjointPair_point _ _)⟩

/-- Two colours acting at `0` and at `1` are in the locus, two acting at one point are not. -/
theorem exists_mem_exists_not_mem [CharZero k]
    {L : StackLine (bunStack (projectiveLine k) (hopfGroup k H))}
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio @χ} (n m : ℕ) :
    (∃ v ∈ (disjointLocus @χ hχ (pairObject n m)).obj (op ⦋0⦌),
      underPoints.operation v = bothAct n m) ∧
    ∃ v ∉ (disjointLocus @χ hχ (pairObject n m)).obj (op ⦋0⦌),
      underPoints.operation v = bothAct n m := by
  let R := algebraVertex (groundSemifree k)
  have hR := isField_ground k
  have : IsLocalRing (reducedComponents R) := @Field.instIsLocalRing _ hR.toField
  have : Nontrivial (reducedComponents R) := hR.nontrivial
  constructor
  · obtain ⟨v, -, -, hv, -, -, h⟩ := exists_line_iff (χ := @χ) (hχ := hχ) n m R
      fun i => if i.val < n + 1 then 0 else 1
    refine ⟨v, h.2 fun i j => ?_, hv⟩
    rw [if_pos i.isLt, if_neg (by change ¬ n + 1 + j.val < n + 1; omega), sub_zero]
    exact isUnit_one
  · obtain ⟨v, -, -, hv, -, -, h⟩ := exists_line_iff (χ := @χ) (hχ := hχ) n m R fun _ => 0
    refine ⟨v, fun hm => not_isUnit_zero (M₀ := reducedComponents R) ?_, hv⟩
    have := h.1 hm 0 0
    rwa [sub_zero] at this

/-- **Example**: there are data of this kind for each group without Lie algebra, so over the
projective line the locus is neither empty nor everything. -/
theorem exists_disjointLocus_ne [CharZero k] [Subsingleton (HopfAlgebra.PointDerivation k H)]
    (n m : ℕ) : ∃ (L : StackLine (bunStack (projectiveLine k) (hopfGroup k H)))
      (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio @χ),
      disjointLocus @χ hχ (pairObject n m) ≠ ⊥ ∧ disjointLocus @χ hχ (pairObject n m) ≠ ⊤ := by
  obtain ⟨⟨v, hv, -⟩, w, hw, -⟩ := exists_mem_exists_not_mem
    (hχ := DetRatioTrivialGroup.isDetRatio_family (X := projectiveLine k) (H := H)) n m
  exact ⟨_, _, DetRatioTrivialGroup.isDetRatio_family,
    fun h => (h ▸ hv : v ∈ (⊥ : SSet.Subcomplex _).obj _), fun h => hw (h ▸ trivial)⟩

/-- The operation that does nothing after two colours have acted on the module. -/
def bothActed (n m : ℕ) : UnderOperation.{u} (pairObject n m) where
  src := Under.mk (pairActs n m).hom
  tgt := Under.mk (pairActs n m).hom
  hom := 𝟙 _
  root := (0 : Fin 1)

/-- **Non-example**: on the projective line, after two colours have acted on the module, the
structure sheaf of the locus is not the restriction of a sheaf of any family. -/
theorem not_surjective_restriction [CharZero k]
    {L : StackLine (bunStack (projectiveLine k) (hopfGroup k H))}
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio @χ} (n m : ℕ) {Z : SSet.{u + 1}}
    (f : Z ⟶ globalAutomorphicFamily @χ hχ) : ¬ Function.Surjective
      ((disjointRestriction @χ hχ (pairObject.{u + 1} n m) f).hom.left.app (op ⦋0⦌)) := by
  let R := algebraVertex (groundSemifree k)
  have hR := isField_ground k
  have : IsLocalRing (reducedComponents R) := @Field.instIsLocalRing _ hR.toField
  let x (i : Fin (n + m + 1 + 1)) : testScheme (reducedComponents R) ⟶ projectiveLine k :=
    LinePoints.point (if i.val < n + 1 then 0 else 1)
  obtain ⟨⟨_, r, i, q, hq⟩, T, rfl⟩ :=
    exists_chain L (⟨moduleObject _, moduleObject _, 𝟙 _⟩ : ModuleOperation.{u + 1}) x
  let A : RootedGlobalChain.{u, u + 1} L := ⟨_, r, i, q, hq⟩
  obtain ⟨v, hv, hρ, hvR⟩ :=
    exists_point_over (χ := @χ) (hχ := hχ) (bothActed n m) R (.left A) rfl rfl
  intro hf
  obtain ⟨M, hM⟩ := hf (structureSheaf (ComposableArrows.mk₀ (bothActed n m).tgt))
  refine structureSheaf_ne (((isLocusAt_module A (pairActs n m).hom (l := leftLabel n m)
    (l' := rightLabel n m) ?_ ?_).2 v hv (hρ ▸ HEq.rfl)).2 ((isDisjointPair_point _ _).2
      fun i j => ?_)) hv hρ hvR f M hM
  · exact compAct_of_index (convolveMap n m) (heckeMap _) (a := (0 : Fin 2)) (b := (0 : Fin 1)) rfl
  · exact compAct_of_index (convolveMap n m) (heckeMap _) (a := (1 : Fin 2)) (b := (0 : Fin 1)) rfl
  · rw [if_pos i.isLt, if_neg (by change ¬ n + 1 + j.val < n + 1; omega), sub_zero]
    exact isUnit_one

/-! ## A half-twisted sheaf over two convolved colours -/

/-- Two convolved colours, as a tuple under them. -/
abbrev convolved (n m : ℕ) : ComposableArrows (Under (pairObject.{u + 1} n m)) 0 :=
  ComposableArrows.mk₀ (Under.mk (convolveMap n m))

/-- The free module of rank one over the ground field. -/
abbrev freeModule (k : Type u) [Field k] : (moduleFamily k) _⦋0⦌ :=
  (moduleCategoryIncl _).app _ (moduleObject (groundSemifree k) (SemifreeModule.unit _))

section Convolved

variable [Subsingleton (HopfAlgebra.PointDerivation k H)]
  {L : StackLine (bunStack (projectiveLine k) (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio @χ}

/-- A point over two convolved colours is over the locus when the coordinates of the first differ
from those of the second by units. -/
theorem mem_range_locusPoints_iff (n m : ℕ)
    {z : (partPoints (globalOperations @χ hχ) (convolved.{u} n m ⋙ Under.forget _)) _⦋0⦌}
    {R : CommAlgCat.{u} k} {c : Fin (n + m + 1 + 1) → R}
    (hz : partChain @χ hχ z =
      .right (.inl (heckeColourChain H (n + m + 1) fun i => LinePoints.point (c i)))) :
    z ∈ Set.range ((locusPoints (convolved n m)).app (op ⦋0⦌)) ↔
      ∀ i j, IsUnit (c (rightLabel n m j) - c (leftLabel n m i)) := by
  obtain ⟨v, hv, ho, h⟩ := exists_underPoint z
  refine h.symm.trans (((isLocusAt_colour (χ := @χ) (hχ := hχ) (heckeColourChain H (n + m + 1)
    fun i => LinePoints.point (c i)) (convolveMap n m) rfl rfl).2 v (hv.trans hz) ?_).trans
      (isDisjointPair_point _ _))
  rw [ho]
  exact HEq.rfl

variable [CharZero k]

/-- For a group without Lie algebra there is a half-twisted sheaf over two convolved colours on the
projective line that is free of rank one at a point over the locus. -/
theorem exists_free (n m : ℕ) :
    ∃ (s : partPoints (globalOperations @χ hχ) (convolved.{u} n m ⋙ Under.forget _) ⟶
        moduleFamily k) (v : (partPoints (disjointLocus.toOperation @χ hχ _) (convolved n m)) _⦋0⦌),
      IsHalfTwistedSection s ∧ (locusPoints (convolved n m) ≫ s).app _ v = freeModule k := by
  obtain ⟨s₀, hs₀, h₀, hfree⟩ := exists_heckeColourSheaf @χ hχ (n + m + 1)
    (σ := convolved n m ⋙ Under.forget _) rfl
  obtain ⟨z, hz, e, he, hb, hez, heu⟩ := hfree fun i =>
    LinePoints.point (if i.val < n + 1 then 0 else 1)
  obtain ⟨v, rfl⟩ := (mem_range_locusPoints_iff n m hz).2 fun i j => by
    rw [if_pos i.isLt, if_neg (by change ¬ n + 1 + j.val < n + 1; omega), sub_zero]
    exact isUnit_one
  have := LanglandsSpectral.quasicategory_moduleBase k
  obtain ⟨s, hs, h, -, hv, -⟩ :=
    (isClosedUnderEquivalences_globalAutomorphic @χ hχ).exists_changed
      (isCoCartesianFibration_moduleFamilyProj k) ((vertex_mem_fullSubcomplex_iff _).1 h₀)
      (A := ⊥) (fun h => h) he hb hez
  exact ⟨s, v, ⟨hs, (vertex_mem_fullSubcomplex_iff _).2 h⟩, hv.trans heu⟩

/-- **Example**: for a group without Lie algebra there is a half-twisted sheaf over two convolved
colours on the projective line whose restriction is free of rank one at a point over the locus. -/
theorem exists_restriction (n m : ℕ) :
    ∃ (s : partPoints (disjointLocus.toOperation @χ hχ _) (convolved n m) ⟶ moduleFamily k)
      (v : (partPoints (disjointLocus.toOperation @χ hχ _) (convolved n m)) _⦋0⦌),
      IsRestriction (𝟙 _) s ∧ s.app _ v = freeModule k := by
  obtain ⟨s, v, h, hv⟩ := exists_free (χ := @χ) (hχ := hχ) n m
  obtain ⟨M, -, hM⟩ := exists_isSection h
  exact ⟨_, v, ⟨M, hM⟩, hv⟩

/-- **Off the locus nothing is kept**: different half-twisted sheaves can have the same
restriction. -/
theorem not_injective_restriction (n m : ℕ) : ¬ Function.Injective
    ((disjointRestriction @χ hχ (pairObject.{u + 1} n m) (𝟙 _)).hom.left.app (op ⦋0⦌)) := by
  have : Nontrivial (reducedComponents (algebraVertex (groundSemifree k))) :=
    (isField_ground k).nontrivial
  obtain ⟨s, hs, h, hfree⟩ := exists_heckeColourSheaf @χ hχ (n + m + 1)
    (σ := convolved n m ⋙ Under.forget _) rfl
  obtain ⟨z, hz, -⟩ := hfree fun _ => LinePoints.point 0
  obtain ⟨t, ht, hst, hne⟩ := exists_ne_of_not_mem ⟨hs, h⟩ (z := z) fun hm => not_isUnit_zero
    (M₀ := reducedComponents (algebraVertex (groundSemifree k))) (by
      have := (mem_range_locusPoints_iff n m hz).1 hm 0 0
      rwa [sub_zero] at this)
  obtain ⟨M, ⟨_, hM⟩, _, hMs⟩ := exists_isSection ⟨hs, h⟩
  obtain ⟨N, ⟨_, hN⟩, _, hNt⟩ := exists_isSection ht
  refine fun hi => hne ?_
  obtain rfl : N = M := hi (hNt.trans (Eq.trans (by congr 2) hMs.symm))
  exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 (hN.symm.trans hM)).2)

end Convolved

end SatakeTheory.DisjointLocusSanity

end
