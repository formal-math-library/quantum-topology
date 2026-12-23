/-
Tests for the contact class over the integers in the direct limit.
-/
import Canon.Lemmas.FloerTheory.ContactIsotopy.Supporting
import Canon.Lemmas.FloerAnalysis.Contact.StripCoordinates
import Canon.Lemmas.StatementNotions.ContactElement.DiscBook
import Canon.Manifold3.Contact.Sanity
import Canon.Models.StatementNotions.ContactElement.Cycle
import Canon.StatementNotions.ContactElement
import Canon.StatementNotions.SignedContactElement
import Canon.StatementNotions.SignedContactElement.Witnesses.SphereCircle
import Canon.StatementNotions.SignedFloerLimit.Sanity
import Canon.Models.StatementNotions.SignedContactElement.SphereCircle

/-!
# Tests for the contact class over the integers in the direct limit

* Example: the standard contact structure of the three-sphere has a contact diagram in whose group
  `ℤ` the integers `1` and `-1` represent the contact class and no others.
* Example: the structure of `S² × S¹` whose open book has annular pages has a contact diagram with
  two generators and the group `ℤ²`.  One of them is never distinguished, and every representative
  of the contact class has the coordinates `0` and `±1`.
* Both examples once more with the manifolds and the forms written out.
* An admissible diagram that comes from an open book is a contact diagram with every generic path of
  almost complex structures.
* Only contact forms have contact diagrams, so the zero form has none; isotopic structures have the
  same contact diagrams.
* A contact diagram has exactly one contact class for a system of orientations, and every
  representative has one parity, that of the distinguished generator.
* Where the counts with signs reduce modulo two, the contact class reduces to the one over the field
  with two elements.
-/

namespace StatementNotions

open FloerTheory FloerTheory.StabilisationValue FloerAnalysis HeegaardFloer Manifold3

open scoped Manifold ContDiff DirectSum Polynomial

variable {X : BasedThreeManifold} {α α' : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {s : X.SpinClass}

/-- Example: the standard structure of the three-sphere has a contact diagram with group `ℤ`, in
which the integers `1` and `-1` represent the contact class and no others. -/
theorem exists_contactDiagram_sphere (s : discSphere.SpinClass) :
    ∃ D : ContactDiagram discSphere ContactSanity.sphereForm s,
      ∀ o : D.vertex.diagram.Orientations, ∃ e : integralGroup D.vertex o ≃+ ℤ,
        ∀ h, IsSignedContactElement D o (.of D.vertex o h) ↔ e h = 1 ∨ e h = -1 := by
  obtain ⟨s₀, hs, -⟩ :=
    BasedDiffeomorphism.existsUnique_pushesForward_preimage discDiffeomorphism s
  let n := (sphereVertex .hat s₀).push discDiffeomorphism hs
  obtain ⟨⟨x⟩, -⟩ := nonempty_spinGenerators s₀
  have hx : x.1 ∈ n.diagram.spinGenerators s :=
    (sphereVertex .hat s₀).spinGenerators_push hs ▸ x.2
  have h0 : n.diagram.genus = 0 := rfl
  have : Subsingleton (n.diagram.spinGenerators s) := subsingleton_spinGenerators h0
  refine ⟨⟨n, ⟨x.1, hx⟩, isContactDiagram_disc ContactSanity.isSupportingOpenBook_sphere x.1⟩,
    fun o => ?_⟩
  obtain ⟨e, he⟩ := exists_equiv_isGeneratorClass_iff (⟨x.1, hx⟩ : n.diagram.spinGenerators s)
    fun a b k => (ContactCurves.CobordismReduction.count_eq_zero_of_genus (J := n.path)
      (or := o) h0 a.1 b.1 k).1
  have hn := SignedFloerLimit.isInCanonicalClass_of_genus_eq_zero h0 ⟨x.1, hx⟩ o
  refine ⟨e, fun h => Iff.trans ?_ Int.natAbs_eq_iff⟩
  constructor
  · rintro ⟨h', hh, e'⟩
    exact ((SignedFloerLimit.of_eq_of_iff hn e).1 e').trans (congrArg Int.natAbs ((he _ h').1 hh))
  · intro h1
    have h2 := e.apply_symm_apply 1
    exact ⟨e.symm 1, (he _ _).2 h2,
      (SignedFloerLimit.of_eq_of_iff hn e).2 (h1.trans (congrArg Int.natAbs h2).symm)⟩

/-- By `e` the group of a contact diagram `D` is `ℤ²`, and the classes of a generator `y` and of the
distinguished one are its basis. -/
def IsBasis (D : ContactDiagram X α s) (y : D.vertex.diagram.spinGenerators s)
    {o : D.vertex.diagram.Orientations} (e : integralGroup D.vertex o ≃+ ℤ × ℤ) : Prop :=
  (∀ h, IsGeneratorClass D.generator h ↔ e h = (0, 1)) ∧
    ∀ h, IsGeneratorClass y h ↔ e h = (1, 0)

/-- Example: on `S² × S¹` the open book with annular pages has a contact diagram whose group is
`ℤ²`, with the classes of its two generators as a basis.  The generator `y` is the distinguished one
of no contact diagram with this Heegaard pair, and the coordinates of the contact class are `0` and
`±1`, in some order. -/
theorem exists_contactDiagram_sphereCircle : ∃ (s : annulusManifold.SpinClass)
    (D : ContactDiagram annulusManifold AnnulusBook.form s) (y : D.vertex.diagram.spinGenerators s)
    (o : D.vertex.diagram.Orientations) (e : integralGroup D.vertex o ≃+ ℤ × ℤ), IsBasis D y e ∧
    (∀ α (D' : ContactDiagram annulusManifold α s) (h : D'.vertex = D.vertex),
      h ▸ D'.generator ≠ y) ∧
    ∀ h, IsSignedContactElement D o (.of D.vertex o h) →
      (e h).1.natAbs + (e h).2.natAbs = 1 := by
  obtain ⟨s, D, y, o, e, φ, f, hn, h1, h2, h3, hf, hz, hpos⟩ :=
    SphereCircle.exists_isCanonicalOrientation
  have key : ∀ α n (h : n = D.vertex) (x : n.diagram.spinGenerators s),
      IsContactDiagram annulusManifold.orientation α n.diagram x.1 → h ▸ x ≠ y := by
    rintro α _ rfl x hx (rfl : x = y)
    have hy : D.generator = x := Subtype.ext (hx.eq_of_isDomain hf hz hpos)
    have h0 := (h2 _).1 (hy ▸ (h1 (e.symm (1, 0))).2 (e.apply_symm_apply _))
    exact absurd ((e.apply_symm_apply _).symm.trans h0) (by simp)
  replace hn := SignedFloerLimit.isInCanonicalClass hn
  refine ⟨s, D, y, o, e, ⟨h2, h1⟩, fun α D' h => key α _ h _ D'.isContactDiagram,
    fun h ⟨g, hg, hc⟩ => ?_⟩
  rcases SignedFloerLimit.exists_keepsParts_of_eq hn hn hc.symm with ⟨F, hF, rfl⟩ | ⟨rfl, -⟩
  · have h4 := SphereCircle.natAbs_eq_of_keepsAxes ((e.symm.trans F.toAddEquiv).trans e)
      (fun c hc => (h3 _).1 (hF.isHomogeneousModulo ((h3 _).2 (by simpa using hc)))) (e g)
    rw [show ((e.symm.trans F.toAddEquiv).trans e) (e g) = e (F g) from
      congrArg (e ∘ F) (e.symm_apply_apply g), (h2 g).1 hg] at h4
    change ((e (F g)).1.natAbs = 0 ∧ (e (F g)).2.natAbs = 1 ∨
      (e (F g)).1.natAbs = 1 ∧ (e (F g)).2.natAbs = 0) at h4
    omega
  · exact absurd (congrArg Prod.snd ((map_zero e).symm.trans ((h2 0).1 hg))) zero_ne_one

/-- Example: this contact structure has a contact diagram. -/
theorem exists_nonempty_contactDiagram :
    ∃ s, Nonempty (ContactDiagram annulusManifold AnnulusBook.form s) := by
  obtain ⟨s, D, -⟩ := exists_contactDiagram_sphereCircle
  exact ⟨s, ⟨D⟩⟩

/-- **The path of almost complex structures is free**: each generic path makes an admissible diagram
that comes from an open book a contact diagram, with its distinguished generator. -/
theorem exists_contactDiagram_eq
    {A : AnalyticDiagram (reversedBased X.orientation X.basepoint).orientation}
    (h0 : A.inclusion A.basepoint = X.basepoint) (hA : A.IsAdmissibleFor .hat s)
    (x : A.spinGenerators s) (hx : IsContactDiagram X.orientation α A x.1) {J : A.StructurePath}
    (hJ : J ∈ GenericPaths A) : ∃ D : ContactDiagram X α s,
      D.vertex = ⟨A, J, h0, hA, hJ⟩ ∧ D.generator ≍ x :=
  ⟨⟨⟨A, J, h0, hA, hJ⟩, x, hx⟩, rfl, .rfl⟩

/-- Only contact forms have contact diagrams. -/
theorem ContactDiagram.isContactForm (D : ContactDiagram X α s) : IsContactForm X.orientation α :=
  let ⟨_, _, _, hL, _⟩ := D.isContactDiagram
  ContactSanity.isContactForm_of_isSupportingOpenBook hL

/-- Non-example: the zero form has no contact diagram. -/
theorem isEmpty_contactDiagram_zero (s : discSphere.SpinClass) :
    IsEmpty (ContactDiagram discSphere (fun _ => 0) s) :=
  ⟨fun D => let ⟨_, L, π, hL, _⟩ := D.isContactDiagram
    ContactSanity.not_isSupportingOpenBook_zero L π hL⟩

/-- Isotopic contact structures have the same contact diagrams, with the same contact classes. -/
theorem exists_isSignedContactElement_iff (hi : IsContactIsotopic X.orientation α α')
    (D : ContactDiagram X α s) : ∃ D' : ContactDiagram X α' s, ∃ h : D'.vertex = D.vertex,
      ∀ o c, IsSignedContactElement D' (h ▸ o) c ↔ IsSignedContactElement D o c :=
  ⟨⟨D.vertex, D.generator, (ContactIsotopy.isContactDiagram_iff hi _ _).1 D.isContactDiagram⟩, rfl,
    fun _ _ => .rfl⟩

/-- **Every contact diagram has a contact class**, for every system of orientations. -/
theorem ContactDiagram.exists_isSignedContactElement (D : ContactDiagram X α s)
    (o : D.vertex.diagram.Orientations) : ∃ c, IsSignedContactElement D o c :=
  let ⟨h, hx, _⟩ := D.existsUnique_isGeneratorClass_integral o
  ⟨_, h, hx, rfl⟩

variable {D : ContactDiagram X α s} {o : D.vertex.diagram.Orientations}
  {c c' : SignedFloerLimit (reversedBased X.orientation X.basepoint) s}

/-- For one system of orientations a contact diagram has at most one contact class. -/
theorem eq_of_isSignedContactElement (h : IsSignedContactElement D o c)
    (h' : IsSignedContactElement D o c') : c = c' := by
  obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := h
  obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := h'
  rfl

open FurtherProofs.OpenBook StepParity in
/-- Every representative of the contact class has one parity, even or odd, that of the distinguished
generator, for systems of orientations in the canonical class. -/
theorem isHomogeneousModulo_of_isSignedContactElement
    {n : FloerVertex (reversedBased X.orientation X.basepoint) .hat s} {o' : n.diagram.Orientations}
    {h : integralGroup n o'} (ho : SignedFloerLimit.IsInCanonicalClass D.vertex o)
    (ho' : SignedFloerLimit.IsInCanonicalClass n o')
    (hc : IsSignedContactElement D o (.of n o' h)) :
    IsHomogeneousModulo (fun x : n.diagram.spinGenerators s => parity x.1) 2 h := by
  obtain ⟨_, ⟨hx, rfl⟩, e⟩ := hc
  exact (SignedFloerLimit.isHomogeneousModulo_iff_of_eq ho' ho e).2 ⟨_, _, hx, fun p hp => by
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp)], rfl⟩

open ContactCurves.CobordismReduction in
open scoped Classical in
/-- **Reduction modulo two**: where the counts with signs reduce to those modulo two, the contact
class over the integers reduces to the one over the field with two elements. -/
theorem exists_isContactElement_of_isSignedContactElement
    (hr : CountsReduce o D.vertex.path (D.vertex.diagram.spinGenerators s))
    (hc : IsSignedContactElement D o c) :
    ∃ (h : integralGroup D.vertex o) (g : D.vertex.floerGroup), c = .of D.vertex o h ∧
      IsModTwoReduction h g ∧ IsContactElement X α (DirectSum.of
        (FloerLimit (reversedBased X.orientation X.basepoint) .hat) s (.of D.vertex g)) := by
  have := AnalyticBridge.finite_generator D.vertex.diagram
  obtain ⟨h, hx, rfl⟩ := hc
  obtain ⟨g, hg, hh⟩ := exists_isModTwoReduction_of_isGeneratorClass hr hx
  exact ⟨h, g, rfl, hh, s, D.vertex, D.generator, g, D.isContactDiagram, hg, rfl⟩

end StatementNotions

namespace Supplements.SignedContactElement

open StatementNotions FloerTheory FloerTheory.StabilisationValue FloerAnalysis HeegaardFloer Manifold3

open scoped Manifold ContDiff

/-- The unit sphere of `ℝ⁴`, oriented as the boundary of the ball, with the basepoint
`(0, 0, -1, 0)`. -/
noncomputable def standardSphere : BasedThreeManifold where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  connectedSpace := isConnected_iff_connectedSpace.1 (isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  orientation := Manifold.sphereOrientation 3
  basepoint := ⟨!₂[0, 0, -1, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]⟩

/-- The form `y₀ dy₁ - y₁ dy₀ + y₂ dy₃ - y₃ dy₂` on the unit sphere of `ℝ⁴`. -/
noncomputable def standardForm (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ :=
  let dy : Fin 4 → (TangentSpace (𝓡 3) y →L[ℝ] ℝ) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) ∘L
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) y
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) y) ℝ (0 : Fin 1)
    (y.1 0 • dy 1 - y.1 1 • dy 0 + y.1 2 • dy 3 - y.1 3 • dy 2)

/-- The example of the three-sphere with all data written out: its standard structure has a contact
diagram with group `ℤ`, in which `1` and `-1` represent the contact class and no other integers. -/
theorem exists_contactDiagram_standardForm (s : standardSphere.SpinClass) :
    ∃ D : ContactDiagram standardSphere standardForm s,
      ∀ o : D.vertex.diagram.Orientations, ∃ e : integralGroup D.vertex o ≃+ ℤ,
        ∀ h, IsSignedContactElement D o (.of D.vertex o h) ↔ e h = 1 ∨ e h = -1 := by
  have h : standardForm = ContactSanity.sphereForm := by
    funext y
    ext v
    rfl
  rw [h]
  exact exists_contactDiagram_sphere s

/-- The product of the unit sphere of `ℝ³` and the circle. -/
abbrev Product : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle

/-- Read through the map `Φ` to the product of the sphere, with the coordinates `(x, h, z)`, and the
circle, with the angle `t`, the form `α` is `z dx - x dz - h dt`. -/
def IsProductForm {X : BasedThreeManifold} (Φ : X.carrier → Product)
    (α : (p : X.carrier) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ) : Prop :=
  ∀ (p : X.carrier) (v : TangentSpace (𝓡 3) p),
    let u : EuclideanSpace ℝ (Fin 3) × ℂ := ((Φ p).1, (Φ p).2)
    let w : EuclideanSpace ℝ (Fin 3) × ℂ := mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℂ)
      (fun q => (((Φ q).1 : EuclideanSpace ℝ (Fin 3)), ((Φ q).2 : ℂ))) p v
    α p ![v] = u.1 2 * w.1 0 - u.1 0 * w.1 2 - u.1 1 * (u.2.re * w.2.im - u.2.im * w.2.re)

/-- The example of `S² × S¹` with its data written out: the form `z dx - x dz - h dt` has a contact
diagram whose group is `ℤ²`, with the classes of the two generators as a basis.  The generator `y`
is the distinguished one of no contact diagram with this Heegaard pair, and the coordinates of the
contact class are `0` and `±1`, in some order. -/
theorem exists_contactDiagram_product :
    ∃ (X : BasedThreeManifold) (Φ : X.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ Product)
      (α : (p : X.carrier) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ) (s : X.SpinClass)
      (D : ContactDiagram X α s) (y : D.vertex.diagram.spinGenerators s)
      (o : D.vertex.diagram.Orientations) (e : integralGroup D.vertex o ≃+ ℤ × ℤ),
      IsProductForm Φ α ∧ IsBasis D y e ∧
        (∀ α (D' : ContactDiagram X α s) (h : D'.vertex = D.vertex), h ▸ D'.generator ≠ y) ∧
        ∀ h, IsSignedContactElement D o (.of D.vertex o h) →
          (e h).1.natAbs + (e h).2.natAbs = 1 := by
  obtain ⟨s, D, y, o, e, h⟩ := exists_contactDiagram_sphereCircle
  refine ⟨annulusManifold, ⟨Equiv.refl _, SphereCircleModel.contMDiff_toProd,
    SphereCircleModel.contMDiff_ofProd⟩, AnnulusBook.form, s, D, y, o, e, fun p v => ?_, h⟩
  rfl

end Supplements.SignedContactElement
