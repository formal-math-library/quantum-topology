import Canon.Lemmas.HigherCat.IntervalVertices
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.Links2.SharpMap
import Canon.Published2.SharpMap

/-!
# Tests for sharp maps and universal weak equivalences

* A map is sharp exactly if the fibre over each vertex of a simplex includes into the part over the
  simplex by a weak equivalence.
* Kan fibrations and projections of products are sharp; the inclusion of a vertex of the interval
  is not.
* Trivial fibrations are universal weak equivalences, and so is every weak equivalence between sharp
  maps; the inclusion of a vertex of the interval, a weak equivalence, is not universal.
-/

namespace Published2.SharpMap.Sanity

open CategoryTheory Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u

variable {X B B' : SSet.{u}} {q : X ⟶ B}

/-! ### Sharp maps -/

/-- The defining property for arbitrary pullback squares. -/
theorem isWeakEquivalence_of_isSharp (hq : IsSharp q) {A A' F T : SSet.{u}} {a : A ⟶ B}
    {w : A' ⟶ A} (hw : HigherCat.IsWeakEquivalence w) {t : T ⟶ X} {π : T ⟶ A} {k : F ⟶ T}
    {r : F ⟶ A'} (sq : IsPullback t π q a) (sq' : IsPullback k r π w) :
    HigherCat.IsWeakEquivalence k :=
  (isWeakEquivalence_baseChange_iff (Over.homMk w : Over.mk (w ≫ a) ⟶ Over.mk a) sq sq').1
    (hq _ hw)

/-- **The criterion by simplices.** A map is sharp if and only if, for every simplex of its target
and every vertex of the simplex, the fibre over the vertex includes into the part over the simplex
by a weak equivalence. -/
theorem isSharp_iff_vertex : IsSharp q ↔ ∀ (n : ℕ) (b : Δ[n] ⟶ B) (v : Δ[0] ⟶ Δ[n]),
    HigherCat.IsWeakEquivalence
      ((Over.pullback q).map (Over.homMk v : Over.mk (v ≫ b) ⟶ Over.mk b)).left := by
  refine ⟨fun hq n b v => hq _ ?_, fun h A' A w hw => ?_⟩
  · have sq : IsPullback (𝟙 Δ[n]) (𝟙 Δ[n]) (𝟙 (Δ[n] : SSet.{u})) (𝟙 Δ[n]) :=
      IsPullback.of_vert_isIso ⟨rfl⟩
    have sq' : IsPullback v (𝟙 Δ[0]) (𝟙 Δ[n]) v := IsPullback.of_vert_isIso ⟨by simp⟩
    exact isWeakEquivalence_vertex_of_fibration sq sq'
  · refine isWeakEquivalence_of_isPullback (fun n b v F T t ρ k r sq sq' => ?_) hw
      (IsPullback.of_hasPullback A.hom q).flip (isPullback_baseChange w q)
    exact (isWeakEquivalence_baseChange_iff (Over.homMk v : Over.mk (v ≫ b) ⟶ Over.mk b) sq sq').1
      (h n b v)

/-- Kan fibrations are sharp. -/
theorem isSharp_of_fibration (q : X ⟶ B) [Fibration q] : IsSharp q :=
  isSharp_iff_vertex.2 fun _ b _ => isWeakEquivalence_vertex_of_fibration
    (IsPullback.of_hasPullback (Over.mk b).hom q).flip (isPullback_baseChange _ q)

/-- The projection of a product to a factor is sharp, whether or not the other factor is a Kan
complex. -/
theorem isSharp_fst (B F : SSet.{u}) : IsSharp (fst B F) := fun _ A w hw =>
  (isWeakEquivalence_baseChange_iff w (isPullback_whiskerRight A.hom F)
    (isPullback_whiskerRight w.left F)).2 (hw.tensor_right F)

/-- Base changes of sharp maps are sharp. -/
theorem isSharp_of_isPullback (hq : IsSharp q) {X' : SSet.{u}} {q' : X' ⟶ B'} {g : X' ⟶ X}
    {f : B' ⟶ B} (sq : IsPullback g q' q f) : IsSharp q' := fun _ A w hw =>
  isWeakEquivalence_of_isSharp hq hw ((IsPullback.of_hasPullback A.hom q').flip.paste_horiz sq)
    (isPullback_baseChange w q')

/-- Composites of sharp maps are sharp. -/
theorem isSharp_comp {p : X ⟶ B} {q : B ⟶ B'} (hp : IsSharp p) (hq : IsSharp q) :
    IsSharp (p ≫ q) := fun _ A w hw =>
  (isWeakEquivalence_baseChange_iff w ((IsPullback.of_hasPullback _ p).flip.paste_vert
    (IsPullback.of_hasPullback A.hom q).flip) ((isPullback_baseChange _ p).paste_vert
      (isPullback_baseChange w q))).2 (hp _ (hq w hw))

/-- The inclusion of a vertex of the interval is not sharp: its fibre over the other vertex is
empty, but the part over the interval is a point. -/
theorem not_isSharp_vertex {v v' : (Δ[0] : SSet.{u}) ⟶ Δ[1]} (hv : v ≠ v') : ¬ IsSharp v := by
  intro h
  have sq : IsPullback (𝟙 Δ[0]) v v (𝟙 Δ[1]) := IsPullback.of_horiz_isIso ⟨by simp⟩
  exact not_isWeakEquivalence_of_ne hv (IsPullback.of_hasPullback v v')
    (isWeakEquivalence_of_isSharp h (HigherCat.isWeakEquivalence_stdSimplex_one_vertex v') sq
      (IsPullback.of_hasPullback v v'))

/-! ### Universal weak equivalences -/

variable {Y Z : Over B} {f : Y ⟶ Z}

/-- The defining property for arbitrary pullback squares. -/
theorem isWeakEquivalence_of_isUniversal (hf : IsUniversalWeakEquivalence f) {A F T : SSet.{u}}
    {a : A ⟶ B} {t : T ⟶ A} {π : T ⟶ Z.left} {k : F ⟶ T} {r : F ⟶ Y.left}
    (sq : IsPullback t π a Z.hom) (sq' : IsPullback k r π f.left) :
    HigherCat.IsWeakEquivalence k :=
  (isWeakEquivalence_baseChange_iff f sq sq').1 (hf a)

/-- A universal weak equivalence is a weak equivalence. -/
theorem isWeakEquivalence_left_of_isUniversal (hf : IsUniversalWeakEquivalence f) :
    HigherCat.IsWeakEquivalence f.left :=
  have sq : IsPullback Z.hom (𝟙 Z.left) (𝟙 B) Z.hom := IsPullback.of_vert_isIso ⟨by simp⟩
  have sq' : IsPullback f.left (𝟙 Y.left) (𝟙 Z.left) f.left := IsPullback.of_vert_isIso ⟨by simp⟩
  isWeakEquivalence_of_isUniversal hf sq sq'

/-- For a map to the base `B` the property is the one of Mathlib: all base changes of the map are
weak equivalences. -/
theorem isUniversal_iff_universally (f : X ⟶ B) :
    IsUniversalWeakEquivalence (Over.homMk f : Over.mk f ⟶ Over.mk (𝟙 B)) ↔
      MorphismProperty.universally (fun _ _ g => HigherCat.IsWeakEquivalence g) f :=
  ⟨fun hf _ _ _ i _ sq => isWeakEquivalence_of_isUniversal hf
    (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 _) i i (𝟙 B)) sq,
    fun hf _ a => hf _ _ _ (isPullback_baseChange (Over.homMk f : Over.mk f ⟶ Over.mk (𝟙 B)) a)⟩

/-- Trivial fibrations, over any base, are universal weak equivalences. -/
theorem isUniversal_of_rlp (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp f.left) :
    IsUniversalWeakEquivalence f := fun _ a =>
  CobordismLow.isWeakEquivalence_of_rlp fun j hj =>
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
      (isPullback_baseChange f a).flip hf j hj

/-- **A weak equivalence between sharp maps is universal**, for example one between Kan
fibrations. -/
theorem isUniversal_of_isSharp (hY : IsSharp Y.hom) (hZ : IsSharp Z.hom)
    (hf : HigherCat.IsWeakEquivalence f.left) : IsUniversalWeakEquivalence f := by
  intro A a
  -- the map `a` is a weak equivalence followed by a Kan fibration
  let d := MorphismProperty.factorizationData SSet.modelCategoryQuillen.J.{u}.rlp.llp
    SSet.modelCategoryQuillen.J.{u}.rlp a
  have hi : HigherCat.IsWeakEquivalence d.i := HigherCat.IsWeakEquivalence.of_anodyneExtensions d.hi
  have : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  have key : ∀ {X : SSet.{u}} {q : X ⟶ B} (_ : IsSharp q), ∃ m : pullback q a ⟶ pullback q d.p,
      HigherCat.IsWeakEquivalence m ∧ m ≫ pullback.fst q d.p = pullback.fst q a ∧
        m ≫ pullback.snd q d.p = pullback.snd q a ≫ d.i := fun {X q} hq => by
    let m : pullback q a ⟶ pullback q d.p := pullback.lift (pullback.fst q a)
      (pullback.snd q a ≫ d.i) (by rw [Category.assoc, d.fac, pullback.condition])
    have h₁ : m ≫ pullback.fst q d.p = pullback.fst q a := pullback.lift_fst _ _ _
    have h₂ : m ≫ pullback.snd q d.p = pullback.snd q a ≫ d.i := pullback.lift_snd _ _ _
    exact ⟨m, isWeakEquivalence_of_isSharp hq hi (IsPullback.of_hasPullback q d.p)
      (IsPullback.of_right (by rw [h₁, d.fac]; exact IsPullback.of_hasPullback q a) h₂
        (IsPullback.of_hasPullback q d.p)), h₁, h₂⟩
  obtain ⟨m, hm, hm₁, hm₂⟩ := key hY
  obtain ⟨n, hn, hn₁, hn₂⟩ := key hZ
  refine hn.of_comp_right ?_
  have h₂ : ∀ {A : SSet.{u}} (a : A ⟶ B),
      ((Over.pullback a).map f).left ≫ pullback.snd Z.hom a = pullback.snd Y.hom a :=
    fun a => pullback.lift_snd _ _ _
  have h : ((Over.pullback a).map f).left ≫ n = m ≫ ((Over.pullback d.p).map f).left := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hn₁, (isPullback_baseChange f a).w,
        (isPullback_baseChange f d.p).w, reassoc_of% hm₁]
    · rw [Category.assoc, Category.assoc, hn₂, reassoc_of% h₂ a, h₂ d.p, hm₂]
  rw [h]
  exact hm.comp (isSharp_of_fibration d.p f hf)

/-- The inclusion of a vertex of the interval, as a map over the interval, is a weak equivalence but
not a universal one: over the other vertex it is the inclusion of the empty set in a point. -/
theorem not_isUniversal_vertex {v v' : (Δ[0] : SSet.{u}) ⟶ Δ[1]} (hv : v' ≠ v) :
    HigherCat.IsWeakEquivalence v ∧
      ¬ IsUniversalWeakEquivalence (Over.homMk v : Over.mk v ⟶ Over.mk (𝟙 Δ[1])) := by
  refine ⟨HigherCat.isWeakEquivalence_stdSimplex_one_vertex v, fun h => ?_⟩
  have sq : IsPullback (𝟙 Δ[0]) v' v' (𝟙 Δ[1]) := IsPullback.of_horiz_isIso ⟨by simp⟩
  exact not_isWeakEquivalence_of_ne hv (IsPullback.of_hasPullback v' v)
    (isWeakEquivalence_of_isUniversal h sq (IsPullback.of_hasPullback v' v))

end Published2.SharpMap.Sanity
