/-
Tests for the contact class in the direct limit of the Floer groups.
-/
import Canon.Lemmas.FloerTheory.ContactIsotopy.Supporting
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.StatementNotions.ContactElement.BookDiagram
import Canon.Lemmas.StatementNotions.ContactElement.DiscBook
import Canon.Lemmas.StatementNotions.SignedContactElement.GeneratorClass
import Canon.Lemmas.StatementNotions.StepMap.PointDiagram
import Canon.Manifold3.ContactSpinClass.Sanity
import Canon.Models.FurtherNotions.AnnulusBook.SpinClass
import Canon.Models.StatementNotions.ContactElement.Cycle
import Canon.Models.StatementNotions.SignedContactElement.SphereCircle
import Canon.StatementNotions.ContactElement
import Canon.StatementNotions.FloerLimit.Sanity

/-!
# Tests for the contact class in the direct limit

* Value of the construction: with two of the three elements of the first of two parts marked, the
  results are the images of their classes in the first summand, and that of the third is none.
* Contact classes are the classes of the distinguished generators of contact diagrams.  These are
  cycles, so every contact diagram gives a contact class.
* The classes that Honda, Kazez and Matić attach to abstract open books are contact classes.
* Example: the standard contact structure of the three-sphere has a contact class, that of the one
  generator of the diagram of genus zero, which comes from the open book with disc pages.
* Example: the structure of `S² × S¹` whose open book has annular pages has a contact diagram with
  two generators and the group `(ℤ/2)²`, the reduction of `ℤ²`.  The contact class is `(0, 1)`, in
  the canonical `Spin^c` structure; the generator with the class `(1, 0)` is never distinguished.
* Only contact forms have contact classes, so the zero form has none; isotopic structures have the
  same contact classes.
* In the limit the contact class of the sphere is not zero, as the Floer groups are natural, and it
  lies in the summand of the canonical `Spin^c` structure.  Every contact class lies in one summand.
* The components of an element that is a contact class in the sense of the compatible families are
  contact classes in the direct limit.
-/

namespace StatementNotions

open FloerTheory FloerTheory.StabilisationValue FloerAnalysis HeegaardFloer Manifold3

open scoped Classical Manifold ContDiff DirectSum Polynomial

variable {X : BasedThreeManifold} {α α' : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {c : ⨁ s, FloerLimit (reversedBased X.orientation X.basepoint) Flavour.hat s}

/-- Value: the contact class is that of a marked generator, in the summand of its part alone.  Take
two parts, three elements with the classes `3`, `5` and `7` in each, the first two of the first part
marked, and doubling as the map to the group of the part.  The results are `6` and `10` in the first
summand; the third element of the first part and those of the second part give none. -/
theorem isContactElement_model_iff (c : ⨁ _ : Bool, ℤ) :
    IsContactElement.model (N := fun _ : Bool => Unit) (G := fun _ _ => Fin 3) (A := fun _ _ => ℤ)
      (fun s _ x => s = true ∧ x ≠ 2) (fun _ _ x h => h = 2 * x + 3) (fun _ _ h => 2 * h) c ↔
        (c true = 6 ∨ c true = 10) ∧ c false = 0 := by
  let _ : DecidableEq Bool := fun a b => Classical.propDecidable (a = b)
  have h1 : ∀ k, DirectSum.of (fun _ : Bool => ℤ) true k true = k := fun k =>
    DirectSum.of_eq_same _ _
  have h0 : ∀ k, DirectSum.of (fun _ : Bool => ℤ) true k false = 0 := fun k =>
    DirectSum.of_eq_of_ne _ _ _ Bool.false_ne_true
  have hc : ∀ k, c true = k → c false = 0 → c = DirectSum.of (fun _ : Bool => ℤ) true k :=
    fun k ht hf => DFinsupp.ext fun
      | true => ht.trans (h1 k).symm
      | false => hf.trans (h0 k).symm
  constructor
  · rintro ⟨_, _, x, _, ⟨rfl, hx⟩, rfl, rfl⟩
    fin_cases x
    · exact ⟨.inl (h1 _), h0 _⟩
    · exact ⟨.inr (h1 _), h0 _⟩
    · exact (hx rfl).elim
  · rintro ⟨ht | ht, hf⟩
    · exact ⟨true, (), 0, 3, ⟨rfl, by decide⟩, by simp, hc 6 ht hf⟩
    · exact ⟨true, (), 1, 5, ⟨rfl, by decide⟩, by simp, hc 10 ht hf⟩

/-- With one part and one group the results are the classes of the marked elements. -/
theorem model_iff_of_unique {G A : Type*} [AddCommMonoid A] {marked : G → Prop}
    {isClass : G → A → Prop} {c : ⨁ _ : Unit, A} :
    IsContactElement.model (N := fun _ : Unit => Unit) (G := fun _ _ => G) (A := fun _ _ => A)
      (fun _ _ => marked) (fun _ _ => isClass) (fun _ _ h => h) c ↔
        ∃ x, marked x ∧ isClass x (c ()) := by
  let _ : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  constructor
  · rintro ⟨_, _, x, h, hx, hh, rfl⟩
    exact ⟨x, hx, (DirectSum.of_eq_same (β := fun _ : Unit => A) _ h).symm ▸ hh⟩
  · rintro ⟨x, hx, hh⟩
    exact ⟨(), (), x, _, hx, hh,
      DFinsupp.ext fun _ => (DirectSum.of_eq_same (β := fun _ : Unit => A) () (c ())).symm⟩

/-- The contact classes are the classes of the distinguished generators of the contact diagrams. -/
theorem isContactElement_iff : IsContactElement X α c ↔
    ∃ (s : X.SpinClass) (D : ContactDiagram X α s) (h : D.vertex.floerGroup),
      IsGeneratorClass D.generator h ∧ c = DirectSum.of
        (FloerLimit (reversedBased X.orientation X.basepoint) .hat) s (.of D.vertex h) :=
  ⟨fun ⟨s, n, x, h, hx, hh, e⟩ => ⟨s, ⟨n, x, hx⟩, h, hh, e⟩,
    fun ⟨s, D, h, hh, e⟩ => ⟨s, D.vertex, D.generator, h, D.isContactDiagram, hh, e⟩⟩

/-- The class that Honda, Kazez and Matić attach to an abstract open book, a basis of arcs of its
page and small pushes of them is a contact class.  Every contact class is one of these, see
`StatementNotions.AbstractOpenBook.isContactElement_iff`. -/
theorem isContactElement_of_abstractOpenBook (h : AbstractOpenBook.IsContactElement X α c) :
    IsContactElement X α c :=
  h.isContactElement

/-- A structure has a contact class exactly when it has a contact diagram, as the distinguished
generator is a cycle. -/
theorem exists_isContactElement_iff :
    (∃ c, IsContactElement X α c) ↔ ∃ s, Nonempty (ContactDiagram X α s) := by
  simp only [isContactElement_iff]
  exact ⟨fun ⟨_, s, D, _⟩ => ⟨s, ⟨D⟩⟩, fun ⟨s, ⟨D⟩⟩ =>
    let ⟨h, hh, _⟩ := D.existsUnique_isGeneratorClass
    ⟨_, s, D, h, hh, rfl⟩⟩

/-- Example: the structure of `S² × S¹` whose open book has annular pages has a contact class. -/
theorem exists_isContactElement_annulus :
    ∃ c, IsContactElement annulusManifold AnnulusBook.form c :=
  let ⟨s, D, _⟩ := SphereCircle.exists_isCancelling
  exists_isContactElement_iff.2 ⟨s, ⟨D⟩⟩

/-- Example: a contact diagram of this structure has two generators and the group `(ℤ/2)²`.  The
distinguished generator has the class `(0, 1)`, and this is the contact class.  The other generator,
with the class `(1, 0)`, is the distinguished one for no structure. -/
theorem exists_contactDiagram_annulus : ∃ (s : annulusManifold.SpinClass)
    (D : ContactDiagram annulusManifold AnnulusBook.form s)
    (y : D.vertex.diagram.spinGenerators s) (e : D.vertex.floerGroup ≃+ ZMod 2 × ZMod 2),
    (∀ g : D.vertex.floerGroup, IsGeneratorClass D.generator g ↔ e g = (0, 1)) ∧
    IsContactElement annulusManifold AnnulusBook.form (DirectSum.of (FloerLimit
      (reversedBased annulusManifold.orientation annulusManifold.basepoint) .hat) s
        (.of D.vertex (e.symm (0, 1)))) ∧
    (∀ g : D.vertex.floerGroup, IsGeneratorClass y g ↔ e g = (1, 0)) ∧
    ∀ α, ¬ IsContactDiagram annulusManifold.orientation α D.vertex.diagram y.1 := by
  obtain ⟨s, D, o, y, h⟩ := SphereCircle.exists_isCancelling
  obtain ⟨_, e, -, -, h2, h3, -⟩ := h.exists_equiv
  obtain ⟨φ, f, hf, h0, hn⟩ := h.exists_isDomain
  refine ⟨s, D, y, e, fun g => h3 g, isContactElement_iff.2
    ⟨s, D, _, (h3 _).2 (e.apply_symm_apply _), rfl⟩, fun g => h2 g, fun α hα =>
      h.not_parity_modEq ?_⟩
  rw [hα.eq_of_isDomain hf h0 hn]

/-- Example: on `S² × S¹` a contact structure has a diagram with two generators, whose classes are
the basis of the group `(ℤ/2)²`, in the canonical `Spin^c` structure.  The contact class is that of
the one generator, and it is the only one that the diagram gives. -/
theorem exists_isContactElement_sphere_prod_circle :
    ∃ (X : BasedThreeManifold) (α : ∀ x : X.carrier, TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
      (s : X.SpinClass) (n : FloerVertex (reversedBased X.orientation X.basepoint) .hat s)
      (x y : n.diagram.spinGenerators s) (e : n.floerGroup ≃+ ZMod 2 × ZMod 2),
      Nonempty (X.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) ∧
      IsContactSpinClass X.orientation α s ∧
      (∀ h, (IsGeneratorClass x h ↔ e h = (1, 0)) ∧ (IsGeneratorClass y h ↔ e h = (0, 1))) ∧
      IsContactElement X α (DirectSum.of (FloerLimit (reversedBased X.orientation X.basepoint) .hat)
        s (.of n (e.symm (0, 1)))) ∧
      ∀ c : ⨁ _ : Unit, n.floerGroup, IsContactElement.model (N := fun _ : Unit => Unit)
        (G := fun _ _ => n.diagram.spinGenerators s) (A := fun _ _ => n.floerGroup)
        (fun _ _ z => IsContactDiagram X.orientation α n.diagram z.1)
        (fun _ _ z h => IsGeneratorClass z h) (fun _ _ h => h) c ↔ e (c ()) = (0, 1) := by
  obtain ⟨s, x, y, e, -, hy, -, he⟩ := HeegaardFloer.AnnulusBook.exists_equiv
  have hd := HeegaardFloer.AnnulusBook.isContactDiagram hy
  refine ⟨HeegaardFloer.AnnulusBook.based, HeegaardFloer.AnnulusBook.form, s,
    HeegaardFloer.AnnulusBook.vertex s, x, y, e, ⟨.refl _⟩,
    HeegaardFloer.AnnulusBook.isContactSpinClass_of_mem y.2, he,
    ⟨s, _, y, _, hd, (he _).2.2 (e.apply_symm_apply _), rfl⟩, fun c => model_iff_of_unique.trans
      ⟨fun ⟨z, hz, hc⟩ => (he _).2.1 ?_, fun h => ⟨y, hd, (he _).2.2 h⟩⟩⟩
  obtain rfl : z = y := Subtype.ext (Subtype.ext
    ((HeegaardFloer.AnnulusBook.eq_finishGenerator hz).trans hy.symm))
  exact hc

/-- Example: the standard structure of the three-sphere has a contact class, and the class at the
diagram is not zero. -/
theorem exists_isContactElement_sphere (s : discSphere.SpinClass) :
    ∃ (n : FloerVertex (reversedBased discSphere.orientation discSphere.basepoint) .hat s)
      (e : n.floerGroup ≃+ ZMod 2),
      IsContactElement discSphere ContactSanity.sphereForm (DirectSum.of
        (FloerLimit (reversedBased discSphere.orientation discSphere.basepoint) .hat) s
          (.of n (e.symm 1))) ∧
      ∀ c : ⨁ _ : Unit, n.floerGroup, IsContactElement.model (N := fun _ : Unit => Unit)
        (G := fun _ _ => n.diagram.spinGenerators s) (A := fun _ _ => n.floerGroup)
        (fun _ _ x => IsContactDiagram discSphere.orientation ContactSanity.sphereForm n.diagram
          x.1)
        (fun _ _ x h => IsGeneratorClass x h) (fun _ _ h => h) c ↔ e (c ()) = 1 := by
  obtain ⟨s₀, hs, -⟩ :=
    BasedDiffeomorphism.existsUnique_pushesForward_preimage discDiffeomorphism s
  let n := (sphereVertex .hat s₀).push discDiffeomorphism hs
  obtain ⟨⟨x⟩, -⟩ := nonempty_spinGenerators s₀
  have hx : x.1 ∈ n.diagram.spinGenerators s :=
    (sphereVertex .hat s₀).spinGenerators_push hs ▸ x.2
  have hsub : Subsingleton (n.diagram.spinGenerators s) :=
    subsingleton_spinGenerators (D := n.diagram) rfl
  have hd := isContactDiagram_disc ContactSanity.isSupportingOpenBook_sphere x.1
  obtain ⟨e, he⟩ := exists_equiv_isGeneratorClass_iff (⟨x.1, hx⟩ : n.diagram.spinGenerators s)
    fun a b : n.diagram.spinGenerators s =>
      levelCount_eq_zero_of_genus_eq_zero (D := n.diagram) rfl n.path a.1 b.1
  exact ⟨n, e, ⟨s, n, ⟨x.1, hx⟩, _, hd, (he _ _).2 (e.apply_symm_apply 1), rfl⟩, fun c =>
    model_iff_of_unique.trans ⟨fun ⟨y, _, hy⟩ => (he y _).1 hy,
      fun h => ⟨⟨x.1, hx⟩, hd, (he _ _).2 h⟩⟩⟩

/-- On the three-sphere the contact class is not zero in the limit, and it lies in the summand of
the canonical `Spin^c` structure.  The hypothesis, that the groups of the diagrams lie in the limit,
is a part of the naturality of the Floer groups. -/
theorem exists_isContactElement_sphere_ne_zero {s : discSphere.SpinClass}
    (hs : ∀ n : FloerVertex (reversedBased discSphere.orientation discSphere.basepoint) .hat s,
      Function.Injective (FloerLimit.of n)) :
    ∃ c, IsContactElement discSphere ContactSanity.sphereForm c ∧ c ≠ 0 ∧
      ∀ t, IsContactSpinClass discSphere.orientation ContactSanity.sphereForm t ∨ c t = 0 := by
  obtain ⟨n, e, hc, -⟩ := exists_isContactElement_sphere s
  refine ⟨_, hc, fun hz => ?_, fun t => .inl ?_⟩
  · rw [← map_zero (DirectSum.of _ s)] at hz
    have h := (map_eq_zero_iff _ (hs n)).1 (DirectSum.of_injective s hz)
    exact one_ne_zero ((e.apply_symm_apply 1).symm.trans ((congrArg e h).trans (map_zero e)))
  · exact (ContactSpinClassSanity.isContactSpinClass_sphereForm_iff t).2
      (SphereVectorField.subsingleton_vectorFieldClass.elim _ _)

/-- Only contact forms have contact classes. -/
theorem isContactForm_of_isContactElement (h : IsContactElement X α c) :
    IsContactForm X.orientation α := by
  obtain ⟨s, n, x, h, ⟨_, L, π, hL, -⟩, -⟩ := h
  exact ContactSanity.isContactForm_of_isSupportingOpenBook hL

/-- Non-example: the zero form has no contact class. -/
theorem not_isContactElement_zero
    (c : ⨁ s, FloerLimit (reversedBased discSphere.orientation discSphere.basepoint) .hat s) :
    ¬ IsContactElement discSphere (fun _ => 0) c := by
  rintro ⟨s, n, x, h, ⟨_, L, π, hL, -⟩, -⟩
  exact ContactSanity.not_isSupportingOpenBook_zero L π hL

/-- Isotopic contact structures have the same contact classes. -/
theorem isContactElement_iff_of_isContactIsotopic (h : IsContactIsotopic X.orientation α α') :
    IsContactElement X α c ↔ IsContactElement X α' c :=
  exists_congr fun _ => exists_congr fun n => exists_congr fun x => exists_congr fun _ =>
    and_congr_left fun _ => ContactIsotopy.isContactDiagram_iff h n.diagram x.1

/-- A contact class lies in one summand. -/
theorem exists_eq_zero_of_isContactElement (h : IsContactElement X α c) :
    ∃ s, ∀ t, t ≠ s → c t = 0 := by
  obtain ⟨s, n, x, h, -, -, rfl⟩ := h
  exact ⟨s, fun t ht => DirectSum.of_eq_of_ne _ _ _ ht⟩

/-- The components of a contact class in the sense of the compatible families, at the vertices with
contact diagrams, are contact classes in the direct limit. -/
theorem isContactElement_of_isContactClass
    {t : totalModule (reversedBased X.orientation X.basepoint) Flavour.hat}
    (ht : IsContactClass X.orientation X.basepoint α t) {s : X.SpinClass}
    {n : FloerVertex (reversedBased X.orientation X.basepoint) Flavour.hat s}
    {x : n.diagram.Generator} (hx : IsContactDiagram X.orientation α n.diagram x)
    (hs : x ∈ n.diagram.spinGenerators s) :
    IsContactElement X α (DirectSum.of
      (FloerLimit (reversedBased X.orientation X.basepoint) Flavour.hat) s
        (FloerLimit.of n ((t s).1 n))) :=
  ⟨s, n, ⟨x, hs⟩, _, hx, (ht.1 s n x hx).1 hs, rfl⟩

end StatementNotions
