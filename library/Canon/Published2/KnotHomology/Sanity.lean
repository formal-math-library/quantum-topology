/-
Tests of knot Floer homology with integer coefficients and of monic graded groups.
-/
import Canon.HeegaardFloer.IntegralHomology.Sanity
import Canon.KnotFloer.HatHomology.Sanity
import Canon.Lemmas.Algebra.DirectSumSingle
import Canon.Lemmas.HeegaardFloer.TorusModel
import Canon.Lemmas.Links2.KnotHomology.PlaneCount
import Canon.Lemmas.Links2.KnotHomology.PlaneOrientation
import Canon.Lemmas.Links2.KnotHomology.SignedHomology
import Canon.Lemmas.Links3.KnotFloer.HatLevels
import Canon.Published2.IndexOneDisks
import Canon.Published2.KnotHomology

/-!
# Tests of knot Floer homology with integer coefficients

* The unknot: on the torus with a meridian and a longitude the group is `ℤ` in the grading of the
  one generator and zero in all others.
* In the plane the real axis and the unit circle without `-i` have one rigid disk, a bigon from `-1`
  to `1`.  With both generators in one grading the group is zero if all basepoints lie off the
  bigon, and `ℤ²` if one lies inside.  With the generators in different gradings each gives a group
  `ℤ`.
* With one basepoint the group is the hat group of the library, over the integers.
* The knot homology of a trefoil, from a grid diagram, is monic; it is a fibred knot.  The degree of
  the group `ℤ` is the greatest one; two copies of `ℤ`, or a finite group, in the greatest degree
  are not monic.
* The group of an Alexander grading is the sum over the Maslov gradings of the groups of hat knot
  Floer homology.
-/

namespace Published2.KnotHomologySanity

noncomputable section

open Complex Set

open HeegaardFloer HeegaardFloer.PlaneModel FloerAnalysis.Orientation

open scoped Manifold ContDiff

/-! ### The unknot -/

section Unknot

variable {c₁ c₂ : Circle}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))}
  (o : CoherentOrientation 𝒥 (torus (TorusModel.meridian c₂)) (torus (TorusModel.longitude c₁)))
  (J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)) (B : Set AngleTorus)
  (s : ↥(torus (TorusModel.meridian c₂) ∩ torus (TorusModel.longitude c₁)) → ℤ)

private theorem signedCount_unknot
    (x y : ↥(torus (TorusModel.meridian c₂) ∩ torus (TorusModel.longitude c₁)))
    {P : WhitneyClass (torus (TorusModel.meridian c₂)) (torus (TorusModel.longitude c₁)) x.1 y.1 →
      Prop}
    (hP : ∀ φ, P φ → ∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (TorusModel.meridian c₂)
      (TorusModel.longitude c₁) φ μ ↔ μ = 1) : o.signedCount J x y P = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => by
    have h1 := (TorusModel.isMaslovIndex_iff x.2 y.2 φ 1).1 ((hP φ h 1).2 rfl)
    exact one_ne_zero h1

private theorem eq_of_mem
    (x y : ↥(torus (TorusModel.meridian c₂) ∩ torus (TorusModel.longitude c₁))) :
    x = y :=
  Subtype.ext ((TorusModel.torus_inter_torus.subset x.2 : x.1 = _).trans
    (TorusModel.torus_inter_torus.subset y.2 : y.1 = _).symm)

/-- The unknot: on the torus with a meridian and a longitude the knot homology is `ℤ` in the grading
of the generator. -/
theorem nonempty_hat_unknot
    (x : ↥(torus (TorusModel.meridian c₂) ∩ torus (TorusModel.longitude c₁))) :
    Nonempty (KnotHomology.hat SymmetricProductSpace.mk (TorusModel.meridian c₂)
      (TorusModel.longitude c₁) B o J s (s x) ≃+ ℤ) := by
  obtain ⟨e⟩ := KnotHomologyLemmas.nonempty_signedHomology_addEquiv o J (G := {y | s y = s x})
    fun y _ z _ => signedCount_unknot o J y z fun φ (h : (∀ μ, HasClassMaslovIndex
      SymmetricProductSpace.mk (TorusModel.meridian c₂) (TorusModel.longitude c₁) φ μ ↔ μ = 1) ∧
      ∀ p ∈ B, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (TorusModel.meridian c₂)
        (TorusModel.longitude c₁) p φ n ↔ n = 0) => h.1
  let : Unique ↥{y | s y = s x} := ⟨⟨⟨x, rfl⟩⟩, fun y => Subtype.ext (eq_of_mem _ _)⟩
  exact ⟨e.trans (Finsupp.uniqueLinearEquiv ℤ ℤ (default : ↥{y | s y = s x})).toAddEquiv⟩

/-- The unknot: it is zero in all other gradings. -/
theorem subsingleton_hat_unknot (t : ℤ) (ht : ∀ x, s x ≠ t) :
    Subsingleton (KnotHomology.hat SymmetricProductSpace.mk (TorusModel.meridian c₂)
      (TorusModel.longitude c₁) B o J s t) := by
  obtain ⟨e⟩ := KnotHomologyLemmas.nonempty_signedHomology_addEquiv o J (G := {y | s y = t})
    (P := fun _ _ φ => (∀ μ, HasClassMaslovIndex
      SymmetricProductSpace.mk (TorusModel.meridian c₂) (TorusModel.longitude c₁) φ μ ↔ μ = 1) ∧
      ∀ p ∈ B, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (TorusModel.meridian c₂)
        (TorusModel.longitude c₁) p φ n ↔ n = 0)
    fun y hy => absurd hy (ht y)
  have : IsEmpty ↥{y | s y = t} := ⟨fun y => ht _ y.2⟩
  exact e.toEquiv.subsingleton

end Unknot

/-! ### One bigon in the plane -/

section Plane

/-- The real axis, as a family of one curve. -/
abbrev axis : Fin 1 → Set ℂ := fun _ => {w | w.im = 0}

/-- The unit circle without the point `-i`, as a family of one curve. -/
abbrev circle : Fin 1 → Set ℂ := fun _ => {w | ‖w‖ = 1 ∧ w ≠ -I}

variable (B : Set ℂ) (o : CoherentOrientation
    ({standardStructure} : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)))
    (torus.model (fun p : Fin 1 → ℂ => p) axis) (torus.model (fun p : Fin 1 → ℂ => p) circle))
  (s : ↥(torus.model (fun p : Fin 1 → ℂ => p) axis ∩ torus.model (fun p : Fin 1 → ℂ => p) circle) →
    ℤ)

/-- The point `-1` of the real axis on the unit circle. -/
def minusPoint : ↥(torus.model (fun p : Fin 1 → ℂ => p) axis ∩
    torus.model (fun p : Fin 1 → ℂ => p) circle) := genMinus

/-- The point `1` of the real axis on the unit circle. -/
def plusPoint : ↥(torus.model (fun p : Fin 1 → ℂ => p) axis ∩
    torus.model (fun p : Fin 1 → ℂ => p) circle) := genPlus

/-- If all basepoints lie off the bigon and both points have one grading, the bigon cancels them. -/
theorem subsingleton_hat_off (hB : ∀ p ∈ B, ‖p‖ < 1 ∧ p.im < 0 ∨ 1 < ‖p‖ ∧ p.im ≠ 0) {t : ℤ}
    (hs : ∀ x, s x = t) :
    Subsingleton
      (KnotHomology.hat (fun p : Fin 1 → ℂ => p) axis circle B o standardStructure s t) :=
  KnotHomologyLemmas.subsingleton_signedHomology o standardStructure genMinus_ne_genPlus (hs _)
    (hs _)
    (fun x _ => eq_genMinus_or_eq_genPlus x)
    (fun _ _ _ _ h => KnotHomologyLemmas.signedCount_eq_zero o h one_ne_zero fun _ hφ =>
      (hφ.1 1).2 rfl)
    (KnotHomologyLemmas.isUnit_signedCount o rfl ⟨hasClassMaslovIndex_bigon_iff bigonClass,
      fun p hp _ => hasClassMultiplicity_bigonClass_iff_of_off (hB p hp)⟩)

/-- With a basepoint inside the bigon nothing counts, and the group is free on the points of its
grading. -/
theorem nonempty_hat_inside {p : ℂ} (hp : p ∈ B) (hn : ‖p‖ < 1) (him : 0 < p.im) (t : ℤ) :
    Nonempty (KnotHomology.hat (fun p : Fin 1 → ℂ => p) axis circle B o standardStructure s t ≃+
      (↥{x | s x = t} →₀ ℤ)) := by
  refine KnotHomologyLemmas.nonempty_signedHomology_addEquiv o standardStructure fun x _ y _ => ?_
  by_cases h : x = genMinus ∧ y = genPlus
  · obtain ⟨rfl, rfl⟩ := h
    exact KnotHomologyLemmas.signedCount_eq_zero_of_not o fun h => zero_ne_one
      ((hasClassMultiplicity_bigonClass_iff_of_im_pos hn him).1 ((h.2 p hp 0).2 rfl))
  · exact KnotHomologyLemmas.signedCount_eq_zero o h one_ne_zero fun _ hφ => (hφ.1 1).2 rfl

/-- If the two points have different gradings, each gives a group `ℤ`. -/
theorem nonempty_hat_graded (h : s minusPoint ≠ s plusPoint)
    (x : ↥(torus.model (fun p : Fin 1 → ℂ => p) axis ∩
      torus.model (fun p : Fin 1 → ℂ => p) circle)) :
    Nonempty (KnotHomology.hat (fun p : Fin 1 → ℂ => p) axis circle B o standardStructure s (s x) ≃+
      ℤ) := by
  have hx : ∀ y, s y = s x → y = x := fun y hy => by
    rcases eq_genMinus_or_eq_genPlus x with rfl | rfl <;>
      rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
    exacts [rfl, absurd hy.symm h, absurd hy h, rfl]
  obtain ⟨e⟩ := KnotHomologyLemmas.nonempty_signedHomology_addEquiv o standardStructure
    (G := {y | s y = s x})
      (P := fun _ _ φ => (∀ μ, HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) axis
      circle φ μ ↔ μ = 1) ∧ ∀ p ∈ B, ∀ n,
        HasClassMultiplicity (fun p : Fin 1 → ℂ => p) axis circle p φ
        n ↔ n = 0) fun y hy z hz => KnotHomologyLemmas.signedCount_eq_zero o
    (fun h => genMinus_ne_genPlus (h.1.symm.trans ((hx y hy).trans ((hx z hz).symm.trans h.2))))
    one_ne_zero fun _ hφ => (hφ.1 1).2 rfl
  let : Unique ↥{y | s y = s x} := ⟨⟨⟨x, rfl⟩⟩, fun y => Subtype.ext (hx _ y.2)⟩
  exact ⟨e.trans (Finsupp.uniqueLinearEquiv ℤ ℤ (default : ↥{y | s y = s x})).toAddEquiv⟩

/-- In the plane there are coherent systems of orientations, to which these values apply. -/
theorem exists_orientation : Nonempty (CoherentOrientation
    ({standardStructure} : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)))
    (torus.model (fun p : Fin 1 → ℂ => p) axis) (torus.model (fun p : Fin 1 → ℂ => p) circle)) :=
  KnotHomologyLemmas.nonempty_coherentOrientation_plane

end Plane

/-! ### Comparison with the hat groups of closed manifolds -/

section Comparison

variable {ι : Type*}

private theorem hat_singleton {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (q : (Fin d → S) → X) (a b : Fin d → Set S) (w : S)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (o : CoherentOrientation 𝒥 (torus.model q a) (torus.model q b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (s : ↥(torus.model q a ∩ torus.model q b) → ι)
      (t : ι) :
    o.signedHomology J (fun _ _ φ => AnalyticDiagram.integralHomology.IsCounted q a b w φ 0)
      {x | s x = t} = KnotHomology.hat q a b {w} o J s t := by
  unfold KnotHomology.hat
  simp only [mem_singleton_iff, forall_eq]
  rfl

/-- With one basepoint the group is the hat Heegaard Floer homology over the integers of the points
of its grading. -/
theorem nonempty_integralHomology_equiv_hat {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} (or : D.Orientations)
    (J : D.StructurePath) (s : D.Generator → ι) (t : ι) :
    Nonempty (D.integralHomology or J .hat {x | s x = t} ≃+
      KnotHomology.hat SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) {D.basepoint} or
        J s
        t) :=
  hat_singleton SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint or J s t ▸
    IntegralHomologySanity.integralHomology_hat_equiv_signedHomology or J {x | s x = t}

/-- The classes that count are those of index one with multiplicity zero at the basepoints. -/
theorem hat_eq_signedHomology {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d k : ℕ} (a b : Fin d → Set S) (w : Fin k → S)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (o : CoherentOrientation 𝒥 (torus a) (torus b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (s : ↥(torus a ∩ torus b) → ι) (t : ι) :
    KnotHomology.hat SymmetricProductSpace.mk a b (range w) o J s t =
      o.signedHomology J (fun _ _ φ => IndexOneDisks.IsIndexOneOver a b w (fun _ => 0) φ)
        {x | s x = t} := by
  unfold KnotHomology.hat
  simp only [forall_mem_range]
  rfl

/-- With Maslov gradings `m` and Alexander gradings `A` of a diagram with finitely many generators,
the group of an Alexander grading is the sum over all Maslov gradings of the groups of hat knot
Floer homology in both gradings. -/
theorem nonempty_hat_equiv_directSum {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X) (a b : Fin d → Set S) (w z : S)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (o : CoherentOrientation 𝒥 (torus.model q a) (torus.model q b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) [Finite ↥(torus.model q a ∩ torus.model q b)]
    {m A : ↥(torus.model q a ∩ torus.model q b) → ℤ}
    (h : IsKnotFilteredComplex.IsRelativeGrading q a b w z m A) (t : ℤ) :
    Nonempty (KnotHomology.hat q a b {w, z} o J A t ≃ₗ[ℤ]
      DirectSum ℤ fun k => FurtherNotions.KnotFloer.IsHatHomology.piece
        (FurtherNotions.KnotFloer.IsHatHomology.differential q a b w z J
          (fun _ _ φ O => o.diskSign J φ O) ℤ) m A k t) :=
  KnotHomology.nonempty_hat_linearEquiv_directSum q a b w z o J h t

end Comparison

/-! ### Monic graded groups -/

open scoped DirectSum in
private theorem isMonic_directSum {M : ℤ → ℤ → ModuleCat ℤ} (m g : ℤ)
    (h : ∀ e i, g < i → Subsingleton (M e i)) (hm : ∀ e, e ≠ m → Subsingleton (M e g))
    (e : Nonempty (M m g ≃ₗ[ℤ] ℤ)) : KnotHomology.IsMonic fun i => ⨁ e, M e i := by
  refine ⟨g, fun i hi => ?_, ?_⟩
  · have := fun e => h e i hi
    infer_instance
  · exact ⟨(AddEquiv.ofBijective (DirectSum.component ℤ ℤ (fun e => M e g) m).toAddMonoidHom
      (DirectSum.component_bijective_of_subsingleton ℤ (fun e => M e g) m hm)).trans
        e.some.toAddEquiv⟩

open scoped DirectSum in
/-- The hat knot Floer homology of a trefoil, of the grid diagram with five columns, is monic: it is
`ℤ` in Alexander grading `1` and zero above. -/
theorem isMonic_trefoil (S : Grid.SignAssignment 5) :
    KnotHomology.IsMonic fun i => ⨁ e : ℤ, KnotFloer.hatHomology (Grid.Diagram.mk 1
      ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩ (by decide) : Grid.Diagram 5)
      S ⟨fun _ => 0, by decide⟩ (e : ℚ) i := by
  refine isMonic_directSum 2 1
    (fun e i hi => KnotFloer.HatHomologySanity.trefoil_subsingleton_of_one_lt S e i hi)
    (fun e he => KnotFloer.HatHomologySanity.trefoil_one_subsingleton S e (by exact_mod_cast he)) ?_
  rw [show (((2 : ℤ) : ℚ)) = 2 by norm_num]
  exact KnotFloer.HatHomologySanity.trefoil_top S

section Monic

variable {H : ℤ → Type} [∀ i, AddCommGroup (H i)]

/-- The degree `g` of the infinite cyclic group is the greatest in which the graded group is not
zero. -/
theorem isMonic_iff_isGreatest :
    KnotHomology.IsMonic H ↔ ∃ g, IsGreatest {i | Nontrivial (H i)} g ∧ Nonempty (H g ≃+ ℤ) := by
  refine exists_congr fun g => ⟨fun ⟨h, ⟨e⟩⟩ => ⟨⟨e.toEquiv.nontrivial, fun i hi => ?_⟩, ⟨e⟩⟩,
    fun ⟨h, e⟩ => ⟨fun i hi => ?_, e⟩⟩
  · exact not_lt.1 fun hlt => not_subsingleton_iff_nontrivial.2 hi (h i hlt)
  · exact not_nontrivial_iff_subsingleton.1 fun hn => hi.not_ge (h.2 hn)

private theorem nonempty_equiv_of_isMonic (hH : KnotHomology.IsMonic H) {g : ℤ} [Nontrivial (H g)]
    (h : ∀ i, g < i → Subsingleton (H i)) : Nonempty (H g ≃+ ℤ) := by
  obtain ⟨g', h', ⟨e⟩⟩ := hH
  rcases lt_trichotomy g g' with hlt | rfl | hlt
  · exact (not_subsingleton ℤ (@Equiv.subsingleton _ _ e.symm.toEquiv (h g' hlt))).elim
  · exact ⟨e⟩
  · exact (not_subsingleton (H g) (h' g hlt)).elim

/-- Two copies of `ℤ` in the greatest degree are not monic. -/
theorem not_isMonic_two {g : ℤ} (h : ∀ i, g < i → Subsingleton (H i)) (e : H g ≃+ ℤ × ℤ) :
    ¬ KnotHomology.IsMonic H := fun hH => by
  have := e.toEquiv.nontrivial
  obtain ⟨e'⟩ := nonempty_equiv_of_isMonic hH h
  have := ((e.symm.trans e').toIntLinearEquiv).finrank_eq
  simp at this

/-- A finite group in the greatest degree is not monic. -/
theorem not_isMonic_finite {g : ℤ} (h : ∀ i, g < i → Subsingleton (H i)) [Nontrivial (H g)]
    [Finite (H g)] : ¬ KnotHomology.IsMonic H := fun hH => by
  obtain ⟨e⟩ := nonempty_equiv_of_isMonic hH h
  exact not_finite_iff_infinite.2 (inferInstance : Infinite ℤ) (Finite.of_equiv _ e.toEquiv)

/-- The zero group is not monic. -/
theorem not_isMonic_zero [∀ i, Subsingleton (H i)] : ¬ KnotHomology.IsMonic H := fun ⟨_, _, ⟨e⟩⟩ =>
  not_subsingleton ℤ e.symm.toEquiv.subsingleton

end Monic

end

end Published2.KnotHomologySanity
