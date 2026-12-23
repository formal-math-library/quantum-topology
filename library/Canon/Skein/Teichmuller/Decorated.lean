import Canon.Skein.Surface.Triangulation.Ideal
import Canon.Topology.IsotopyClasses
import Canon.Topology.MappingClassGroup.CentralExtension
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Decorated ideal triangulations and the action of mapping classes

A decorated ideal triangulation of a punctured surface has a distinguished corner in each of its
triangles.  The mapping classes of the oriented surface act on the isotopy classes of the positive
ones, and carry the triangles of a class bijectively to those of its image.

## Main definitions

* `PuncturedSurface.DecoratedIdealTriangulation`: the decorated ideal triangulations.
* `PuncturedSurface.DecoratedTriangulations S o`: their isotopy classes, for an orientation `o`.
* `PuncturedSurface.mappingClassAction o`: the action of the mapping class group on the classes.
* `PuncturedSurface.DecoratedIdealTriangulation.triangleMap o m x`: the bijection induced by a
  mapping class `m` from the triangles of a class `x` to the triangles of its image.
-/

noncomputable section

open Set CategoryTheory CombinatorialTriangulation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace CombinatorialTriangulation

open unitInterval in
def idealTriangleDisc : C(I × I, idealTriangle) where
  toFun p := ⟨⟨![(2 - p.1 - p.2) / 4, (1 + p.1) / 4, (1 + p.2) / 4], fun j => by
      have := p.1.2.2; have := p.2.2.2; have := p.1.2.1; have := p.2.2.1
      fin_cases j <;> simp <;> linarith,
    by simp [Fin.sum_univ_three]; ring⟩, fun j => by
      have := p.1.2.2; have := p.2.2.2; have := p.1.2.1; have := p.2.2.1
      fin_cases j <;> simp <;> intro h <;> linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
    fin_cases j <;> simp <;> fun_prop

end CombinatorialTriangulation

namespace DiscOrientation

variable {X : Type*} [TopologicalSpace X] (o : DiscOrientation X)

def orientationPreserving : Subgroup (X ≃ₜ X) where
  carrier := {h | ∀ φ : C(unitInterval × unitInterval, X),
    (h : C(X, X)).comp φ ∈ o.discs ↔ φ ∈ o.discs}
  one_mem' _ := Iff.rfl
  mul_mem' {h g} hh hg φ := (hh ((g : C(X, X)).comp φ)).trans (hg φ)
  inv_mem' {h} hh φ := by
    rw [← hh]
    exact iff_of_eq (congrArg (· ∈ o.discs) (ContinuousMap.ext fun x => by simp))

end DiscOrientation

namespace PuncturedSurface

variable (S : PuncturedSurface 𝓝 F)

structure DecoratedIdealTriangulation where
  triangulation : S.IdealTriangulation
  corner : triangulation.1.Face → Fin 3

namespace DecoratedIdealTriangulation

variable {S} (τ : S.DecoratedIdealTriangulation)

def decoratedFace (f : τ.triangulation.1.Face) (x : idealTriangle) : S.carrier :=
  τ.triangulation.2.toFun ⟨f, ⟨⟨fun j => x.1.1 (j - τ.corner f), fun _ => x.1.2.1 _, by
    rw [← x.1.2.2]; exact Fintype.sum_equiv (Equiv.subRight _) _ _ fun _ => rfl⟩,
    fun j => x.2 (j - τ.corner f)⟩⟩

def triangles : Set (idealTriangle → S.carrier) := range τ.decoratedFace

def cornerVertex (t : τ.triangulation.1.Face) (k : Fin 3) : Fin 3 := τ.corner t + k

def arcSide (t : τ.triangulation.1.Face) (k : Fin 3) : Fin 3 := τ.corner t + k + 1

def arc (t : τ.triangulation.1.Face) (k : Fin 3) : τ.triangulation.1.Edge :=
  τ.triangulation.1.side t (τ.arcSide t k)

def arcSet (t : τ.triangulation.1.Face) (k : Fin 3) : Set S.carrier :=
  τ.triangulation.2.edge (τ.arc t k)

variable (S) in
def forgetDecoration : Codiscrete S.DecoratedIdealTriangulation ⥤ Codiscrete S.IdealTriangulation :=
  Codiscrete.functorOfFun triangulation

def IsDecoratedFlip (τ' : S.DecoratedIdealTriangulation) (x y : τ.triangulation.1.Face)
    (x' y' : τ'.triangulation.1.Face) : Prop :=
  x ≠ y ∧ x' ≠ y' ∧ τ.arc x 1 = τ.arc y 2 ∧ τ'.arc x' 0 = τ'.arc y' 1 ∧
    (∀ a, τ.triangulation.2.edge a ≠ τ'.arcSet x' 0) ∧
    τ'.arcSet x' 1 = τ.arcSet y 1 ∧ τ'.arcSet x' 2 = τ.arcSet x 2 ∧
    τ'.arcSet y' 0 = τ.arcSet y 0 ∧ τ'.arcSet y' 2 = τ.arcSet x 0 ∧
    (∃ σ : {f // f ≠ x ∧ f ≠ y} ≃ {f // f ≠ x' ∧ f ≠ y'},
      ∀ f, τ'.decoratedFace (σ f) = τ.decoratedFace f) ∧
    range (τ'.decoratedFace x') ∪ range (τ'.decoratedFace y') =
      range (τ.decoratedFace x) ∪ range (τ.decoratedFace y) ∧
    (∀ ε > (0 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ p : ↥idealTriangle, 1 - δ < p.1.1 0 →
      ∃ q : ↥idealTriangle, 1 - ε < q.1.1 0 ∧ τ'.decoratedFace x' q = τ.decoratedFace x p) ∧
    ∀ ε > (0 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ q : ↥idealTriangle, 1 - δ < q.1.1 0 →
      ∃ p : ↥idealTriangle, 1 - ε < p.1.1 1 ∧ τ.decoratedFace x p = τ'.decoratedFace y' q

def faceDisc (f : τ.triangulation.1.Face) : C(unitInterval × unitInterval, S.carrier) :=
  τ.triangulation.2.toFun.comp ((⟨Sigma.mk f, continuous_sigmaMk
    (σ := fun _ : τ.triangulation.1.Face => {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1})⟩ :
    C(_, _)).comp idealTriangleDisc)

def IsPositive (o : DiscOrientation S.carrier) : Prop := ∀ f, τ.faceDisc f ∈ o.discs

instance : MulAction (S.carrier ≃ₜ S.carrier) S.DecoratedIdealTriangulation where
  smul h τ := ⟨⟨τ.triangulation.1,
    { toFun := (h : C(S.carrier, S.carrier)).comp τ.1.2.toFun,
      isQuotientMap := h.isQuotientMap.comp τ.1.2.isQuotientMap,
      apply_eq_iff := fun x y => h.injective.eq_iff.trans (τ.1.2.apply_eq_iff x y) }⟩, τ.corner⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- `h` carries `τ` onto `τ'` with the matching `σ` of triangles: it takes the decorated triangle
`f` onto the decorated triangle `σ f` up to a reparametrisation of the standard triangle that keeps
each of its sides. -/
def IsCarriedBy (τ' : S.DecoratedIdealTriangulation) (h : S.carrier ≃ₜ S.carrier)
    (σ : τ.triangulation.1.Face ≃ τ'.triangulation.1.Face) : Prop :=
  ∀ f, ∃ φ : ↥idealTriangle ≃ₜ ↥idealTriangle, (∀ x j, (φ x).1.1 j = 0 ↔ x.1.1 j = 0) ∧
    τ'.decoratedFace (σ f) = h ∘ τ.decoratedFace f ∘ φ

/-- Two decorated ideal triangulations are isotopic when a homeomorphism of the punctured surface
that is isotopic to the identity through homeomorphisms carries one onto the other. -/
def IsIsotopic (τ' : S.DecoratedIdealTriangulation) : Prop :=
  ∃ h, Homeomorph.IsotopicThrough ⊤ h 1 ∧ ∃ σ, τ.IsCarriedBy τ' h σ

/-- A homeomorphism that carries `τ` onto `τ'`, conjugated by `g`, carries `g • τ` onto `g • τ'`
with the same matching of triangles. -/
theorem IsCarriedBy.smul {τ τ' : S.DecoratedIdealTriangulation} {h : S.carrier ≃ₜ S.carrier}
    {σ : τ.triangulation.1.Face ≃ τ'.triangulation.1.Face} (H : τ.IsCarriedBy τ' h σ)
    (g : S.carrier ≃ₜ S.carrier) : (g • τ).IsCarriedBy (g • τ') (g * h * g⁻¹) σ := fun f => by
  obtain ⟨φ, hφ, e⟩ := H f
  refine ⟨φ, hφ, funext fun x => ?_⟩
  change g (τ'.decoratedFace (σ f) x) = (g * h * g⁻¹) (g (τ.decoratedFace f (φ x)))
  rw [e]; simp [Homeomorph.mul_apply, Homeomorph.inv_apply]

/-- Moving `τ` by `g` is carried out by `g`, every triangle keeping its name. -/
theorem isCarriedBy_smul (g : S.carrier ≃ₜ S.carrier) :
    τ.IsCarriedBy (g • τ) g (Equiv.refl _) :=
  fun _ => ⟨Homeomorph.refl _, fun _ _ => Iff.rfl, rfl⟩

end DecoratedIdealTriangulation

open DecoratedIdealTriangulation

def DecoratedTriangulations (o : DiscOrientation S.carrier) : Type _ :=
  Quot fun τ τ' : {τ : S.DecoratedIdealTriangulation // τ.IsPositive o} => IsIsotopic τ.1 τ'.1

/-- Two triangles of positive decorated ideal triangulations are the same triangle up to isotopy:
a homeomorphism isotopic to the identity carries the one triangulation onto the other and the one
triangle onto the other. -/
def SameTriangle (o : DiscOrientation S.carrier)
    (p q : Σ τ : {τ : S.DecoratedIdealTriangulation // τ.IsPositive o}, τ.1.triangulation.1.Face) :
    Prop :=
  ∃ h, Homeomorph.IsotopicThrough ⊤ h 1 ∧ ∃ σ, p.1.1.IsCarriedBy q.1.1 h σ ∧ σ p.2 = q.2

/-- The triangles of positive decorated ideal triangulations, up to isotopy. -/
def ClassTriangle (o : DiscOrientation S.carrier) : Type _ := Quot (S.SameTriangle o)

variable {S}

/-- The isotopy class of decorated ideal triangulations to which a triangle up to isotopy
belongs. -/
def ClassTriangle.triangulation {o : DiscOrientation S.carrier} (t : S.ClassTriangle o) :
    S.DecoratedTriangulations o :=
  Quot.lift (fun p => Quot.mk _ p.1) (fun _ _ ⟨h, hh, σ, hσ, _⟩ => Quot.sound ⟨h, hh, σ, hσ⟩) t

/-- The set `τ̇` of decorated triangles of an isotopy class `x` of positive decorated ideal
triangulations: the triangles up to isotopy that belong to `x`. -/
abbrev classTriangles {o : DiscOrientation S.carrier} (x : S.DecoratedTriangulations o) :
    Type _ :=
  {t : S.ClassTriangle o // t.triangulation = x}

/-- An orientation-preserving homeomorphism moves positive decorated ideal triangulations to
positive ones. -/
def smulPositive {o : DiscOrientation S.carrier} (g : o.orientationPreserving)
    (τ : {τ : S.DecoratedIdealTriangulation // τ.IsPositive o}) :
    {τ : S.DecoratedIdealTriangulation // τ.IsPositive o} :=
  ⟨g.1 • τ.1, fun f => by
    have e : (g.1 • τ.1).faceDisc f = (g.1 : C(S.carrier, S.carrier)).comp (τ.1.faceDisc f) :=
      ContinuousMap.ext fun _ => rfl
    exact e ▸ (g.2 _).2 (τ.2 f)⟩

/-- An orientation-preserving homeomorphism that is isotopic to the identity through such ones is
isotopic to the identity. -/
theorem isotopicThrough_top_of_mem {o : DiscOrientation S.carrier}
    {n : o.orientationPreserving}
    (hn : n ∈ Homeomorph.isotopicToOne o.orientationPreserving) :
    Homeomorph.IsotopicThrough ⊤ (n : S.carrier ≃ₜ S.carrier) 1 := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hn
  exact Homeomorph.isotopicThrough_iff.2
    ⟨F, h0, h1, fun t => (hF t).imp fun _ hk => ⟨trivial, hk.2⟩⟩

/-- The action of the orientation-preserving homeomorphisms on the classes of positive decorated
ideal triangulations. -/
def homeomorphAction (o : DiscOrientation S.carrier) :
    o.orientationPreserving →* Equiv.Perm (S.DecoratedTriangulations o) :=
  have hg (g : S.carrier ≃ₜ S.carrier) ⦃τ τ' : S.DecoratedIdealTriangulation⦄
      (hτ : IsIsotopic τ τ') : IsIsotopic (g • τ) (g • τ') := by
    obtain ⟨h, hh, σ, hσ⟩ := hτ
    exact ⟨g * h * g⁻¹, hh.conj (Subgroup.mem_top g), σ, IsCarriedBy.smul hσ g⟩
  { toFun := fun g =>
      { toFun := Quot.map (smulPositive g) fun _ _ h => hg g.1 h
        invFun := Quot.map (smulPositive g⁻¹) fun _ _ h => hg g⁻¹.1 h
        left_inv := Quot.ind fun τ => congrArg (Quot.mk _) (Subtype.ext (inv_smul_smul g.1 τ.1))
        right_inv := Quot.ind fun τ => congrArg (Quot.mk _) (Subtype.ext (smul_inv_smul g.1 τ.1)) }
    map_one' := Equiv.ext (Quot.ind fun τ => congrArg (Quot.mk _) (Subtype.ext (one_smul _ τ.1)))
    map_mul' := fun g h => Equiv.ext (Quot.ind fun τ =>
      congrArg (Quot.mk _) (Subtype.ext (mul_smul g.1 h.1 τ.1))) }

/-- The action of the mapping class group `M_Σ` of the oriented punctured surface, the group of its
orientation-preserving homeomorphisms modulo those isotopic to the identity through such
homeomorphisms, on the groupoid `Δ̃_Σ`: the class of `g` sends the isotopy class of a positive
decorated ideal triangulation `τ` to the class of `g • τ`.  Every ordered pair of objects of `Δ̃_Σ`
has a single morphism, so a permutation of the objects is all of the action.

See more: kashaev-quantization-teichmuller p.6
See more: kashaev-quantization-teichmuller p.5
See more: kashaev-quantization-teichmuller p.3
See more: kashaev-quantization-teichmuller p.6
Convention: mapping classes are isotopy classes of orientation-preserving homeomorphisms of the punctured surface, and decorated ideal triangulations are taken up to isotopy, with positively oriented triangles. -/
def mappingClassAction (o : DiscOrientation S.carrier) :
    o.orientationPreserving ⧸ Homeomorph.isotopicToOne o.orientationPreserving →*
      Equiv.Perm (S.DecoratedTriangulations o) :=
  QuotientGroup.lift _ (homeomorphAction o) fun n hn => MonoidHom.mem_ker.2 <| Equiv.ext <|
    Quot.ind fun τ => (Quot.sound
      ⟨n.1, isotopicThrough_top_of_mem hn, Equiv.refl _, τ.1.isCarriedBy_smul n.1⟩).symm

/-- The action of the orientation-preserving homeomorphisms on triangles up to isotopy. -/
def homeomorphTriangleAction (o : DiscOrientation S.carrier) :
    o.orientationPreserving →* Equiv.Perm (S.ClassTriangle o) :=
  let act (g : o.orientationPreserving)
      (p : Σ τ : {τ : S.DecoratedIdealTriangulation // τ.IsPositive o}, τ.1.triangulation.1.Face) :
      Σ τ : {τ : S.DecoratedIdealTriangulation // τ.IsPositive o}, τ.1.triangulation.1.Face :=
    ⟨smulPositive g p.1, p.2⟩
  have hg (g : o.orientationPreserving) ⦃p q⦄ (hpq : S.SameTriangle o p q) :
      S.SameTriangle o (act g p) (act g q) := by
    obtain ⟨h, hh, σ, hσ, e⟩ := hpq
    exact ⟨g.1 * h * g.1⁻¹, hh.conj (Subgroup.mem_top g.1), σ, IsCarriedBy.smul hσ g.1, e⟩
  have hr {p q : Σ τ : {τ : S.DecoratedIdealTriangulation // τ.IsPositive o},
      τ.1.triangulation.1.Face} (h₁ : p.1 = q.1) (h₂ : HEq p.2 q.2) :
      Quot.mk (S.SameTriangle o) p = Quot.mk _ q :=
    congrArg (Quot.mk _) (Sigma.ext h₁ h₂)
  { toFun := fun g =>
      { toFun := Quot.map (act g) (hg g)
        invFun := Quot.map (act g⁻¹) (hg g⁻¹)
        left_inv := Quot.ind fun p => hr (Subtype.ext (inv_smul_smul g.1 p.1.1)) HEq.rfl
        right_inv := Quot.ind fun p => hr (Subtype.ext (smul_inv_smul g.1 p.1.1)) HEq.rfl }
    map_one' := Equiv.ext (Quot.ind fun p => hr (Subtype.ext (one_smul _ p.1.1)) HEq.rfl)
    map_mul' := fun g h => Equiv.ext (Quot.ind fun p =>
      hr (Subtype.ext (mul_smul g.1 h.1 p.1.1)) HEq.rfl) }

/-- The action of the mapping class group on triangles up to isotopy. -/
def triangleAction (o : DiscOrientation S.carrier) :
    o.orientationPreserving ⧸ Homeomorph.isotopicToOne o.orientationPreserving →*
      Equiv.Perm (S.ClassTriangle o) :=
  QuotientGroup.lift _ (homeomorphTriangleAction o) fun n hn => MonoidHom.mem_ker.2 <| Equiv.ext <|
    Quot.ind fun p => (Quot.sound
      ⟨n.1, isotopicThrough_top_of_mem hn, Equiv.refl _, p.1.1.isCarriedBy_smul n.1, rfl⟩).symm

/-- The action on triangles lies over the action on triangulations. -/
theorem triangulation_triangleAction {o : DiscOrientation S.carrier}
    (m : o.orientationPreserving ⧸ Homeomorph.isotopicToOne o.orientationPreserving)
    (t : S.ClassTriangle o) :
    (triangleAction o m t).triangulation = mappingClassAction o m t.triangulation := by
  induction m using QuotientGroup.induction_on
  induction t using Quot.inductionOn
  rfl

/-- The bijection `m : τ̇ → m(τ̇)` induced by a mapping class `m` between the triangles of a class
`x` of positive decorated ideal triangulations and those of `m(x)`: the class of `g` takes the
triangle `f` of `τ` to the triangle of `g • τ` with the same name, whose parametrisation is
composed with `g`, so that distinguished corners go to distinguished corners.

See more: kashaev-quantization-teichmuller p.6
See more: kashaev-quantization-teichmuller p.5
See more: kashaev-quantization-teichmuller p.3
See more: kashaev-quantization-teichmuller p.6
Convention: triangles of isotopic triangulations are identified along homeomorphisms isotopic to the identity that carry the one triangulation onto the other. -/
def DecoratedIdealTriangulation.triangleMap (o : DiscOrientation S.carrier)
    (m : o.orientationPreserving ⧸ Homeomorph.isotopicToOne o.orientationPreserving)
    (x : S.DecoratedTriangulations o) :
    classTriangles x ≃ classTriangles (mappingClassAction o m x) :=
  (triangleAction o m).subtypeEquiv fun t => by
    rw [triangulation_triangleAction]
    exact (Equiv.apply_eq_iff_eq _).symm

end PuncturedSurface
