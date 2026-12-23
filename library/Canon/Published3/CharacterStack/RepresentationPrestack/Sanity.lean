/-
Tests for the quotient of the representations of a group by conjugation.
-/
import Canon.CharacterStack.Basic.Sanity
import Canon.Published3.CharacterStack.RepresentationPrestack
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Tests for the quotient of the representations of a group by conjugation

* the points of the representation functor of an infinite cyclic group over `R` are the elements
  of `G(R)` (`existsUnique_rep_generator`);
* two points over `R` are joined by an arrow over the identity of `R` exactly when their
  representations are conjugate by an element of `G(R)` (`exists_hom_iff`), and the arrows from a
  point to itself over the identity are the elements of `G(R)` that commute with the
  representation (`bijOn_elt`);
* for the trivial group `Γ`, the arrows over an algebra map `R → S` between any two points are the
  elements of `G(S)`, as for trivial torsors (`nonempty_equiv_of_subsingleton`);
* every point can be extended along every algebra map (`exists_isHomLift`), and every arrow is
  cocartesian (`isStronglyCocartesian`), so that the prestack is a category cofibred in groupoids
  over the commutative algebras;
* for the functor of points of an affine group scheme `G`, sending a point to the trivial torsor
  with the equivariant map of its representation is a fully faithful functor to the quotient
  stack `[Hom(Γ, G) / G]` over the commutative algebras (`toQuotientStack`,
  `toQuotientStack_comp_p`, `full_toQuotientStack`, `faithful_toQuotientStack`).  For the
  fundamental group of a path-connected space this stack is the character stack.  The functor is
  not an equivalence, because torsors need not be trivial (`not_essSurj_toQuotientStack`).
-/

namespace Published3

open CategoryTheory

universe u v w

section Points

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{v}) {Γ : Type w} [Group Γ]

/-- The points over `R` of the representation functor of an infinite cyclic group are the elements
of `G(R)`: for every element `g` there is exactly one point at which the generator goes to `g`. -/
theorem existsUnique_rep_generator (R : CommAlgCat.{u} k) (g : G.obj R) :
    ∃! p : RepresentationPoint G (Multiplicative ℤ), ∃ h : p.ring = R,
      G.map (eqToHom h) (p.rep (.ofAdd 1)) = g := by
  refine ⟨⟨R, zpowersHom _ g⟩, ⟨rfl, by simp⟩, ?_⟩
  rintro ⟨S, ρ⟩ ⟨h, h'⟩
  obtain rfl : S = R := h
  congr 1
  refine MonoidHom.ext_mint ?_
  simpa using h'

variable {G}

/-- Two points with values in `R` are joined by an arrow over the identity of `R` exactly when their
representations are conjugate by an element of `G(R)`. -/
theorem exists_hom_iff {R : CommAlgCat.{u} k} (ρ σ : Γ →* G.obj R) :
    (∃ φ : (⟨R, ρ⟩ : (representationPrestack G Γ).obj) ⟶ ⟨R, σ⟩,
      (representationPrestack G Γ).p.map φ = 𝟙 R) ↔
      ∃ a : G.obj R, ∀ γ, σ γ = a * ρ γ * a⁻¹ := by
  constructor
  · rintro ⟨φ, h⟩
    refine ⟨φ.elt, fun γ => ?_⟩
    have h1 := φ.conj γ
    have h2 : φ.map = 𝟙 R := h
    rw [h2] at h1
    simpa using h1.symm
  · rintro ⟨a, h⟩
    exact ⟨(⟨𝟙 R, a, fun γ => by simp [h γ]⟩ : RepresentationPoint.Hom _ _), rfl⟩

/-- The arrows from a point to itself over the identity of the algebra are the elements of the group
that commute with the representation. -/
theorem bijOn_elt (p : RepresentationPoint G Γ) :
    Set.BijOn (fun φ : p ⟶ p => φ.elt) {φ | φ.map = 𝟙 p.ring}
      (Subgroup.centralizer (Set.range p.rep)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro φ (h : φ.map = 𝟙 p.ring)
    simp only [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    rintro _ ⟨γ, rfl⟩
    have h1 := φ.conj γ
    rw [h] at h1
    rw [mul_inv_eq_iff_eq_mul] at h1
    simpa using h1.symm
  · rintro φ (h : φ.map = 𝟙 p.ring) ψ (h' : ψ.map = 𝟙 p.ring) (e : φ.elt = ψ.elt)
    exact RepresentationPoint.Hom.ext (h.trans h'.symm) e
  · intro a ha
    simp only [SetLike.mem_coe, Subgroup.mem_centralizer_iff] at ha
    refine ⟨(⟨𝟙 _, a, fun γ => ?_⟩ : RepresentationPoint.Hom p p), rfl, rfl⟩
    rw [mul_inv_eq_iff_eq_mul]
    simpa using (ha _ ⟨γ, rfl⟩).symm

/-- Every point can be extended along every algebra map. -/
theorem exists_isHomLift (p : (representationPrestack G Γ).obj) {S : CommAlgCat.{u} k}
    (f : (representationPrestack G Γ).p.obj p ⟶ S) :
    ∃ (q : (representationPrestack G Γ).obj) (φ : p ⟶ q),
      (representationPrestack G Γ).p.IsHomLift f φ :=
  let q : RepresentationPoint G Γ := ⟨S, (G.map f).hom.comp p.rep⟩
  let φ : RepresentationPoint.Hom p q := ⟨f, 1, fun γ => by
    rw [one_mul, inv_one, mul_one]
    rfl⟩
  ⟨q, φ, Functor.IsHomLift.map (p := (representationPrestack G Γ).p) (a := p) (b := q) φ⟩

/-- An arrow out of `p` factors uniquely through any given arrow `φ` out of `p`, over every
factorisation of its algebra map. -/
theorem existsUnique_comp_eq {p q b : RepresentationPoint G Γ} (φ : p ⟶ q) (φ' : p ⟶ b)
    (g : q.ring ⟶ b.ring) (h : φ.map ≫ g = φ'.map) : ∃! χ : q ⟶ b, χ.map = g ∧ φ ≫ χ = φ' := by
  refine ⟨(⟨g, φ'.elt * (G.map g φ.elt)⁻¹, fun γ => ?_⟩ : RepresentationPoint.Hom q b),
    ⟨rfl, RepresentationPoint.Hom.ext h (inv_mul_cancel_right _ _)⟩, ?_⟩
  · rw [← φ'.conj, ← φ.conj, ← h, G.map_comp]
    simp [mul_assoc]
  · rintro χ ⟨rfl, rfl⟩
    exact RepresentationPoint.Hom.ext rfl (mul_inv_cancel_right _ _).symm

/-- Every arrow of the quotient prestack is cocartesian. -/
theorem isStronglyCocartesian {p q : (representationPrestack G Γ).obj} (φ : p ⟶ q) :
    (representationPrestack G Γ).p.IsStronglyCocartesian
      ((representationPrestack G Γ).p.map φ) φ where
  universal_property' {b} g φ' _ := by
    have h : (representationPrestack G Γ).p.map φ ≫ g = (representationPrestack G Γ).p.map φ' :=
      IsHomLift.eq_of_isHomLift _ _ _
    obtain ⟨χ, ⟨rfl, e⟩, hχ⟩ := existsUnique_comp_eq (p := p) (q := q) (b := b) φ φ' g h
    refine ⟨χ, ⟨Functor.IsHomLift.map (p := (representationPrestack G Γ).p) (a := q) (b := b) χ,
      e⟩, fun χ' h' => ?_⟩
    have := h'.1
    exact hχ χ' ⟨(IsHomLift.eq_of_isHomLift (representationPrestack G Γ).p _ χ').symm, h'.2⟩

/-- For the trivial group `Γ` the prestack is that of the trivial torsors: the arrows over an
algebra map `R → S` between any two points are the elements of `G(S)`. -/
theorem nonempty_equiv_of_subsingleton [Subsingleton Γ] (p q : RepresentationPoint G Γ)
    (f : p.ring ⟶ q.ring) : Nonempty ({φ : p ⟶ q // φ.map = f} ≃ G.obj q.ring) :=
  ⟨{ toFun := fun φ => φ.1.elt
     invFun := fun a => ⟨(⟨f, a, fun γ => by
       rw [Subsingleton.elim γ 1]
       simp⟩ : RepresentationPoint.Hom p q), rfl⟩
     left_inv := fun φ => Subtype.ext (RepresentationPoint.Hom.ext φ.2.symm rfl)
     right_inv := fun _ => rfl }⟩

end Points

section Stack

open AffineGroup CharacterStack

open scoped TensorProduct

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra k R] [Algebra k S] [Algebra k T]
  {Γ : Type w} [Group Γ]

/-- The map of the trivial torsors over an algebra map `f : R → S` given by a point `a` of
`G(S)`: on points `(s, g) ↦ (f s, a⁻¹ * g)`. -/
noncomputable def torsorMap (f : R →ₐ[k] S) (a : Points k H S) : R ⊗[k] H →ₐ[k] S ⊗[k] H :=
  Algebra.TensorProduct.lift ((Torsor.trivialStr k H S).comp f)
    (Points.map (Torsor.trivialStr k H S) a⁻¹ * Torsor.universalPoint k H S).hom
    fun _ _ => Commute.all _ _

/-- The map of trivial torsors given by a point lies over the map of the bases. -/
theorem torsorMap_comp_trivialStr (f : R →ₐ[k] S) (a : Points k H S) :
    (torsorMap f a).comp (Torsor.trivialStr k H R) = (Torsor.trivialStr k H S).comp f :=
  AlgHom.ext fun r => by simp [torsorMap, Torsor.trivialStr_apply]

/-- The map of trivial torsors given by `a` sends the universal point `g` to `a⁻¹ * g`. -/
theorem map_torsorMap_universalPoint (f : R →ₐ[k] S) (a : Points k H S) :
    Points.map (torsorMap f a) (Torsor.universalPoint k H R) =
      Points.map (Torsor.trivialStr k H S) a⁻¹ * Torsor.universalPoint k H S := by
  apply Points.ext
  intro x
  simp [torsorMap, Torsor.universalPoint]

/-- An algebra map of the functions on the trivial torsors that lies over `f : R → S` is a map of
torsors exactly when the image `q` of the universal point satisfies `q (s, g h) = q (s, g) h`. -/
theorem isHom_trivial_iff (f : R →ₐ[k] S) (φ : R ⊗[k] H →ₐ[k] S ⊗[k] H)
    (hφ : φ.comp (Torsor.trivialStr k H R) = (Torsor.trivialStr k H S).comp f) :
    Torsor.IsHom f (Torsor.trivial k H R) (Torsor.trivial k H S) φ ↔
      Points.map (Torsor.trivialCoact k H S) (Points.map φ (Torsor.universalPoint k H R)) =
        Points.map (Algebra.TensorProduct.includeLeft : S ⊗[k] H →ₐ[k] (S ⊗[k] H) ⊗[k] H)
          (Points.map φ (Torsor.universalPoint k H R)) * Torsor.pointOuter S := by
  have h1 : Points.map (Algebra.TensorProduct.map φ (AlgHom.id k H)) (Torsor.pointInner R) =
      Points.map (Algebra.TensorProduct.includeLeft : S ⊗[k] H →ₐ[k] (S ⊗[k] H) ⊗[k] H)
        (Points.map φ (Torsor.universalPoint k H R)) :=
    Points.ext fun x => by simp [Torsor.pointInner, Torsor.universalPoint]
  have h2 : Points.map (Algebra.TensorProduct.map φ (AlgHom.id k H)) (Torsor.pointOuter R) =
      Torsor.pointOuter S :=
    Points.ext fun x => by simp [Torsor.pointOuter]
  have e1 : Points.map ((Algebra.TensorProduct.map φ (AlgHom.id k H)).comp
      (Torsor.trivialCoact k H R)) (Torsor.universalPoint k H R) =
        Points.map (Algebra.TensorProduct.includeLeft : S ⊗[k] H →ₐ[k] (S ⊗[k] H) ⊗[k] H)
          (Points.map φ (Torsor.universalPoint k H R)) * Torsor.pointOuter S := by
    rw [Points.map_comp, Torsor.map_trivialCoact_universalPoint, map_mul, h1, h2]
  constructor
  · intro h
    rw [← e1, ← Points.map_comp]
    congr 2
    exact AlgHom.ext h.2
  · intro h
    refine ⟨fun r => AlgHom.congr_fun hφ r, fun b => AlgHom.congr_fun
      (Torsor.algHom_ext_trivial (φ := (Torsor.trivialCoact k H S).comp φ)
        (ψ := (Algebra.TensorProduct.map φ (AlgHom.id k H)).comp (Torsor.trivialCoact k H R))
        ?_ ?_) b⟩
    · refine AlgHom.ext fun r => ?_
      have hr := AlgHom.congr_fun hφ r
      simp only [AlgHom.comp_apply] at hr ⊢
      rw [hr, Torsor.trivialCoact_trivialStr, Torsor.trivialCoact_trivialStr,
        Algebra.TensorProduct.map_tmul, hr, AlgHom.id_apply]
    · rw [e1, ← h, Points.map_comp]

/-- The map of trivial torsors given by a point commutes with the action. -/
theorem isHom_torsorMap (f : R →ₐ[k] S) (a : Points k H S) :
    Torsor.IsHom f (Torsor.trivial k H R) (Torsor.trivial k H S) (torsorMap f a) := by
  rw [isHom_trivial_iff f _ (torsorMap_comp_trivialStr f a), map_torsorMap_universalPoint, map_mul,
    map_mul, Torsor.map_trivialCoact_universalPoint, Torsor.map_includeLeft_universalPoint,
    Torsor.map_trivialCoact_map_trivialStr, mul_assoc]

/-- Different points give different maps of trivial torsors. -/
theorem torsorMap_injective (f : R →ₐ[k] S) :
    Function.Injective (torsorMap (H := H) f) := by
  intro a b h
  have h1 := congrArg (fun φ => Points.map φ (Torsor.universalPoint k H R)) h
  simp only [map_torsorMap_universalPoint] at h1
  exact inv_injective (Torsor.map_trivialStr_injective _ _ (mul_right_cancel h1))

/-- Every map of the trivial torsors over `f : R → S` is given by a point of `G(S)`. -/
theorem exists_eq_torsorMap (f : R →ₐ[k] S) (φ : R ⊗[k] H →ₐ[k] S ⊗[k] H)
    (h : Torsor.IsHom f (Torsor.trivial k H R) (Torsor.trivial k H S) φ) :
    ∃ a : Points k H S, φ = torsorMap f a := by
  have hφ : φ.comp (Torsor.trivialStr k H R) = (Torsor.trivialStr k H S).comp f := AlgHom.ext h.1
  let ψ : S ⊗[k] H →ₐ[k] S ⊗[k] H := Algebra.TensorProduct.lift (Torsor.trivialStr k H S)
    (Points.map φ (Torsor.universalPoint k H R)).hom fun _ _ => Commute.all _ _
  have hψ : ψ.comp (Torsor.trivialStr k H S) = Torsor.trivialStr k H S :=
    AlgHom.ext fun r => by simp [ψ, Torsor.trivialStr_apply]
  have hu : Points.map ψ (Torsor.universalPoint k H S) =
      Points.map φ (Torsor.universalPoint k H R) :=
    Points.ext fun x => by simp [ψ, Torsor.universalPoint]
  obtain ⟨a, ha, -⟩ := Torsor.existsUnique_eq_translate ψ ((Torsor.isHom_trivial_iff ψ hψ).2
    (by rw [hu]; exact (isHom_trivial_iff f φ hφ).1 h))
  refine ⟨a⁻¹, Torsor.algHom_ext_trivial (by rw [hφ, torsorMap_comp_trivialStr]) ?_⟩
  rw [← hu, ha, Torsor.map_translate_universalPoint, map_torsorMap_universalPoint, inv_inv]

/-- The maps of trivial torsors compose as the arrows of the quotient prestack do. -/
theorem torsorMap_comp (f : R →ₐ[k] S) (g : S →ₐ[k] T) (a : Points k H S) (b : Points k H T) :
    torsorMap (g.comp f) (b * Points.map g a) = (torsorMap g b).comp (torsorMap f a) := by
  refine Torsor.algHom_ext_trivial ?_ ?_
  · rw [torsorMap_comp_trivialStr, AlgHom.comp_assoc, torsorMap_comp_trivialStr,
      ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, torsorMap_comp_trivialStr]
  · rw [Points.map_comp, map_torsorMap_universalPoint, map_torsorMap_universalPoint, map_mul,
      map_torsorMap_universalPoint, ← Points.map_comp, torsorMap_comp_trivialStr, Points.map_comp,
      mul_inv_rev, map_mul, map_inv (Points.map g), mul_assoc]

/-- The neutral element gives the identity of the trivial torsor. -/
theorem torsorMap_id : torsorMap (H := H) (AlgHom.id k R) 1 = AlgHom.id k (R ⊗[k] H) := by
  refine Torsor.algHom_ext_trivial ?_ ?_
  · rw [torsorMap_comp_trivialStr]
    rfl
  · rw [map_torsorMap_universalPoint, inv_one, map_one, one_mul, Points.map_id]

/-- The map of trivial torsors given by `a` carries the point of `ρ` to the point of `σ` exactly
when `a` conjugates the extension of `ρ` into `σ`. -/
theorem isHom_ofRep_iff (f : R →ₐ[k] S) (a : Points k H S) (ρ : Γ →* Points k H R)
    (σ : Γ →* Points k H S) :
    HomQuotientPoint.IsHom f (HomQuotientPoint.ofRep ρ) (HomQuotientPoint.ofRep σ)
      (torsorMap f a) ↔ ∀ γ, a * Points.map f (ρ γ) * a⁻¹ = σ γ := by
  have key : ∀ γ : Γ, Points.map (torsorMap f a) (HomQuotientPoint.trivialRep ρ γ) =
      (Torsor.universalPoint k H S)⁻¹ * Points.map (Torsor.trivialStr k H S)
        (a * Points.map f (ρ γ) * a⁻¹) * Torsor.universalPoint k H S := by
    intro γ
    rw [HomQuotientPoint.trivialRep_apply, map_mul, map_mul, map_inv, map_torsorMap_universalPoint,
      ← Points.map_comp, torsorMap_comp_trivialStr, Points.map_comp, map_mul, map_mul, map_inv]
    group
  constructor
  · rintro ⟨-, h⟩ γ
    have h1 := (key γ).symm.trans ((h γ).trans (HomQuotientPoint.trivialRep_apply σ γ))
    exact Torsor.map_trivialStr_injective _ _ (mul_left_cancel (mul_right_cancel h1))
  · intro h
    refine ⟨isHom_torsorMap f a, fun γ => (key γ).trans ?_⟩
    rw [h γ]
    exact (HomQuotientPoint.trivialRep_apply σ γ).symm

variable (k H Γ)

/-- The functor from the quotient prestack of the representations of `Γ` in the affine group scheme
`G = Spec H` to the quotient stack `[Hom(Γ, G) / G]`: a homomorphism `ρ : Γ → G(R)` goes to the
trivial torsor over `R` with the equivariant map of `ρ`. -/
noncomputable def toQuotientStack :
    (representationPrestack (points k H) Γ).obj ⥤ (homQuotientStack k H Γ).obj where
  obj p := ⟨p.ring, HomQuotientPoint.ofRep p.rep⟩
  map {p q} (φ : RepresentationPoint.Hom p q) :=
    ⟨(φ.map, torsorMap φ.map.hom φ.elt), (isHom_ofRep_iff _ _ _ _).2 φ.conj⟩
  map_id _ := Subtype.ext (Prod.ext rfl torsorMap_id)
  map_comp _ _ := Subtype.ext (Prod.ext rfl (torsorMap_comp _ _ _ _))

/-- The functor to the quotient stack is a functor over the commutative `k`-algebras. -/
theorem toQuotientStack_comp_p : toQuotientStack k H Γ ⋙ (homQuotientStack k H Γ).p =
    (representationPrestack (points k H) Γ).p :=
  rfl

/-- Every map between the points of two homomorphisms in the quotient stack comes from the
quotient prestack. -/
theorem full_toQuotientStack : (toQuotientStack k H Γ).Full :=
  ⟨fun {p q} ψ => by
    obtain ⟨⟨f, φ⟩, h⟩ := ψ
    obtain ⟨a, rfl⟩ := exists_eq_torsorMap f.hom φ h.1
    exact ⟨(⟨f, a, (isHom_ofRep_iff _ _ _ _).1 h⟩ : RepresentationPoint.Hom p q), rfl⟩⟩

/-- Different arrows of the quotient prestack are different in the quotient stack. -/
theorem faithful_toQuotientStack : (toQuotientStack k H Γ).Faithful :=
  ⟨fun {p q} (φ ψ : RepresentationPoint.Hom p q) h => by
    have h1 : φ.map = ψ.map := congrArg (fun χ => χ.1.1) h
    have h2 : torsorMap φ.map.hom φ.elt = torsorMap ψ.map.hom ψ.elt :=
      congrArg (fun χ => χ.1.2) h
    rw [h1] at h2
    exact RepresentationPoint.Hom.ext h1 (torsorMap_injective _ h2)⟩

/-- The functor to the quotient stack is not an equivalence in general: over the real numbers the
point of the stack `[Hom(Γ, μ₂) / μ₂]` with the torsor `Spec ℂ` does not come from a
homomorphism. -/
theorem not_essSurj_toQuotientStack :
    ¬ (toQuotientStack ℝ (MonoidAlgebra ℝ (Multiplicative (ZMod 2))) Γ).EssSurj := by
  intro h
  obtain ⟨p, ⟨e⟩⟩ := h.mem_essImage ⟨CommAlgCat.of ℝ ℝ, complexPoint Γ⟩
  obtain ⟨⟨f, -⟩, -⟩ := e.hom
  obtain ⟨⟨-, φ⟩, -⟩ := e.inv
  exact Torsor.isEmpty_algHom_complexTorsor.false
    ((f.hom.comp Torsor.unitSection).comp φ)

end Stack

end Published3
