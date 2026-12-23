import Canon.RingTheory.ClusterAlgebra.ExchangePattern
import Canon.Skein.Cluster.FockGoncharov.Torus
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.IsConnected
import Mathlib.RingTheory.HahnSeries.Multiplication


noncomputable section

open CategoryTheory

universe u w

namespace AlgebraicGeometry

structure PositiveTorus : Type 1 where
  Λ : Type
  [addCommGroup : AddCommGroup Λ]
  [free : Module.Free ℤ Λ]
  [finite : Module.Finite ℤ Λ]

instance (H : PositiveTorus) : AddCommGroup H.Λ := H.addCommGroup

instance (H : PositiveTorus) : Module.Free ℤ H.Λ := H.free

instance (H : PositiveTorus) : Module.Finite ℤ H.Λ := H.finite

namespace PositiveTorus

variable (H : PositiveTorus)

abbrev positiveFunctions := latticeTorus.positiveRationalFunctions H.Λ

/-- The character `X^v` of a split torus, for a vector `v` of its character lattice, as a positive
rational function: the monomial with exponent `v` and coefficient `1`.

See more: fock-goncharov-cluster-ensembles p.4
See more: fock-goncharov-moduli-local-systems p.55
See more: fock-goncharov-cluster-ensembles p.3
See more: fock-goncharov-cluster-ensembles p.3 -/
def character (v : H.Λ) : H.positiveFunctions := by
  classical
  refine ⟨algebraMap (AddMonoidAlgebra ℚ H.Λ) _ (.single v 1), .single v 1, 1,
    AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero,
    one_ne_zero, fun m => ?_, fun m => ?_, by rw [map_one, mul_one]⟩ <;>
  simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] <;>
  split_ifs <;> norm_num

end PositiveTorus

@[ext]
structure PositiveMap (H₁ H₂ : PositiveTorus) where
  pullback : H₂.positiveFunctions → H₁.positiveFunctions
  map_add' : ∀ f g h : H₂.positiveFunctions, (h : (torusScheme ℚ H₂.Λ).functionField) = f + g →
    (pullback h : (torusScheme ℚ H₁.Λ).functionField) = pullback f + pullback g
  map_mul' : ∀ f g h : H₂.positiveFunctions, (h : (torusScheme ℚ H₂.Λ).functionField) = f * g →
    (pullback h : (torusScheme ℚ H₁.Λ).functionField) = pullback f * pullback g

instance : Category PositiveTorus where
  Hom := PositiveMap
  id _ := ⟨id, fun _ _ _ e => e, fun _ _ _ e => e⟩
  comp ψ φ := ⟨ψ.pullback ∘ φ.pullback, fun _ _ _ e => ψ.map_add' _ _ _ (φ.map_add' _ _ _ e),
    fun _ _ _ e => ψ.map_mul' _ _ _ (φ.map_mul' _ _ _ e)⟩

@[ext]
structure PositiveBirationalIso (H₁ H₂ : PositiveTorus) where
  pullback : (torusScheme ℚ H₂.Λ).functionField ≃+* (torusScheme ℚ H₁.Λ).functionField
  mapsTo_pullback : Set.MapsTo pullback H₂.positiveFunctions H₁.positiveFunctions
  mapsTo_pullback_symm : Set.MapsTo pullback.symm H₁.positiveFunctions H₂.positiveFunctions

/-- The groupoid of isomorphisms of `Pos`: its objects are the split tori, and a morphism
`H₁ ⟶ H₂` is an isomorphism of function fields from `H₂` to `H₁` that maps the positive functions
of each torus to those of the other. In `ψ ≫ φ` the pullback of `φ` is applied first.

See more: fock-goncharov-cluster-ensembles p.4
See more: fock-goncharov-moduli-local-systems p.55
See more: fock-goncharov-cluster-ensembles p.3
See more: fock-goncharov-cluster-ensembles p.4 -/
def PositiveTorus.Birational : Type 1 := PositiveTorus

namespace PositiveTorus.Birational

variable (H : PositiveTorus.Birational)

instance : AddCommGroup (PositiveTorus.Λ H) := PositiveTorus.addCommGroup H

instance : Module.Free ℤ (PositiveTorus.Λ H) := PositiveTorus.free H

end PositiveTorus.Birational

instance : Groupoid PositiveTorus.Birational where
  Hom := PositiveBirationalIso
  id _ := ⟨RingEquiv.refl _, fun _ hx => hx, fun _ hx => hx⟩
  comp ψ φ := ⟨φ.pullback.trans ψ.pullback, fun _ hx => ψ.mapsTo_pullback (φ.mapsTo_pullback hx),
    fun _ hx => φ.mapsTo_pullback_symm (ψ.mapsTo_pullback_symm hx)⟩
  id_comp _ := PositiveBirationalIso.ext (RingEquiv.ext fun _ => rfl)
  comp_id _ := PositiveBirationalIso.ext (RingEquiv.ext fun _ => rfl)
  assoc _ _ _ := PositiveBirationalIso.ext (RingEquiv.ext fun _ => rfl)
  inv ψ := ⟨ψ.pullback.symm, ψ.mapsTo_pullback_symm, ψ.mapsTo_pullback⟩
  inv_comp ψ := PositiveBirationalIso.ext (RingEquiv.ext ψ.pullback.symm_apply_apply)
  comp_inv ψ := PositiveBirationalIso.ext (RingEquiv.ext ψ.pullback.apply_symm_apply)

def PositiveTorus.Birational.toPos : PositiveTorus.Birational ⥤ PositiveTorus where
  obj H := H
  map {H₁ H₂} ψ :=
    show PositiveMap H₁ H₂ from ⟨fun f => ⟨ψ.pullback f, ψ.mapsTo_pullback f.2⟩,
      fun _ _ _ e => by simp only [e, map_add], fun _ _ _ e => by simp only [e, map_mul]⟩

@[ext]
structure PositiveTorus.Point (H : PositiveTorus) (P : Type w)
    [ClusterAlgebra.CoefficientSemifield P] where
  toFun : H.positiveFunctions → P
  map_add' : ∀ f g h : H.positiveFunctions, (h : (torusScheme ℚ H.Λ).functionField) = f + g →
    toFun h = toFun f + toFun g
  map_mul' : ∀ f g h : H.positiveFunctions, (h : (torusScheme ℚ H.Λ).functionField) = f * g →
    toFun h = toFun f * toFun g

variable {P : Type w} [ClusterAlgebra.CoefficientSemifield P]

def PositiveTorus.Point.map {H₁ H₂ : PositiveTorus} (ψ : PositiveBirationalIso H₁ H₂)
    (l : H₁.Point P) : H₂.Point P where
  toFun f := l.toFun ⟨ψ.pullback f, ψ.mapsTo_pullback f.2⟩
  map_add' f g h e := l.map_add' _ _ _ (by simp only [e, map_add])
  map_mul' f g h e := l.map_mul' _ _ _ (by simp only [e, map_mul])

def PositiveTorus.Point.mapPos {H₁ H₂ : PositiveTorus} (ψ : PositiveMap H₁ H₂)
    (l : H₁.Point P) : H₂.Point P where
  toFun f := l.toFun (ψ.pullback f)
  map_add' _ _ _ e := l.map_add' _ _ _ (ψ.map_add' _ _ _ e)
  map_mul' _ _ _ e := l.map_mul' _ _ _ (ψ.map_mul' _ _ _ e)

def PositiveBirationalIso.tropicalization {H₁ H₂ : PositiveTorus} (ψ : PositiveBirationalIso H₁ H₂)
    (A : Type w) [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A] :
    H₁.Point (Tropical Aᵒᵈ) → H₂.Point (Tropical Aᵒᵈ) :=
  PositiveTorus.Point.map ψ

def PositiveMap.tropicalMap {H₁ H₂ : PositiveTorus} (ψ : PositiveMap H₁ H₂)
    (A : Type w) [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A] :
    H₁.Point (Tropical Aᵒᵈ) → H₂.Point (Tropical Aᵒᵈ) :=
  PositiveTorus.Point.mapPos ψ

/-- A positive space: a coordinate groupoid in which any two objects are joined by a morphism,
with a functor to the groupoid of positive birational isomorphisms of split tori. The groupoid
may be empty.

See more: fock-goncharov-cluster-ensembles p.4
See more: fock-goncharov-moduli-local-systems p.55
See more: fock-goncharov-cluster-ensembles p.3
See more: fock-goncharov-cluster-ensembles p.4 -/
structure PositiveSpace where
  G : Type u
  [groupoid : Groupoid.{u} G]
  [isPreconnected : IsPreconnected G]
  ψ : G ⥤ PositiveTorus.Birational

instance (X : PositiveSpace.{u}) : Groupoid.{u} X.G := X.groupoid

instance (X : PositiveSpace.{u}) : IsPreconnected X.G := X.isPreconnected

namespace PositiveSpace

def tautological (G : Type u) [Groupoid G] [IsPreconnected G] (H : PositiveTorus) : PositiveSpace :=
  ⟨G, (Functor.const G).obj (show PositiveTorus.Birational from H)⟩

variable (X : PositiveSpace.{u})

def universallyLaurent (α : X.G) : Subring (torusScheme ℚ (X.ψ.obj α).Λ).functionField :=
  ⨅ (β : X.G) (f : β ⟶ α), (algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj β).Λ) _).range.comap
    (PositiveBirationalIso.pullback (X.ψ.map f)).toRingHom

/-- The ring `L(X)` of universally Laurent polynomials of a positive space `X`, read in the chart
`α`: the rational functions on the coordinate torus `H_α` whose pullback to every coordinate torus
`H_β`, along every morphism `β ⟶ α` of the coordinate groupoid, is a Laurent polynomial with
integer coefficients in the characters of `H_β`, that is, a regular function on the split torus
`H_β` over `ℤ`. These are the global regular functions of the prescheme glued from the coordinate
tori.

See more: fock-goncharov-cluster-ensembles p.4
See more: fock-goncharov-cluster-ensembles p.39
Convention: the ring is given as a subring of the field of rational functions of one chart α, of which the coordinate tori of the other charts are dense open parts; the transition maps identify the subrings given by any two charts. -/
def universallyLaurentInt (α : X.G) : Subring (torusScheme ℚ (X.ψ.obj α).Λ).functionField :=
  ⨅ (β : X.G) (f : β ⟶ α), ((algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj β).Λ) _).comp
    (AddMonoidAlgebra.mapRingHom (X.ψ.obj β).Λ (Int.castRingHom ℚ))).range.comap
    (PositiveBirationalIso.pullback (X.ψ.map f)).toRingHom

abbrev affineClosureInt (α : X.G) : Scheme.{0} := Spec (.of (X.universallyLaurentInt α))

def pointsFunctor (P : Type w) [ClusterAlgebra.CoefficientSemifield P] :
    X.G ⥤ Type w where
  obj α := (X.ψ.obj α).Point P
  map f := TypeCat.ofHom (PositiveTorus.Point.map (X.ψ.map f))
  map_id α := by
    rw [X.ψ.map_id]
    rfl
  map_comp f g := by
    rw [X.ψ.map_comp]
    rfl

/-- The `P`-points `X(P)` of a positive space `X`: the points `H_α(P)` of all the coordinate tori,
glued along a coherent system of transition maps, in the form that this quotient takes at an
object `α₀`, the set `H_{α₀}(P)`, into which `ofChart` carries the points of each chart.

Convention: `X(P)` is presented at a base object `α₀`. For every coherent system of transition maps the quotient of the disjoint union of the `H_α(P)` is in bijection with `H_{α₀}(P)`, by `h ↦ ofChart (ψ_{α,α₀}) h` on each `H_α(P)`, and under it the loops at `α₀` act as the fundamental group does on `X(P)`. -/
abbrev points (α₀ : X.G) (P : Type w) [ClusterAlgebra.CoefficientSemifield P] : Type w :=
  (X.pointsFunctor P).obj α₀

def ofChart {α α₀ : X.G} (f : α ⟶ α₀) (l : (X.ψ.obj α).Point P) : X.points α₀ P :=
  (X.pointsFunctor P).map f l

def fundamentalGroupAction (α₀ : X.G) (P : Type w) [ClusterAlgebra.CoefficientSemifield P] :
    Aut α₀ →* Equiv.Perm (X.points α₀ P) where
  toFun γ := ((X.pointsFunctor P).mapIso γ).toEquiv
  map_one' := Equiv.ext fun l => by
    change (X.pointsFunctor P).map (𝟙 α₀) l = l
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_mul' γ δ := Equiv.ext fun l => by
    change (X.pointsFunctor P).map (δ.hom ≫ γ.hom) l = _
    rw [CategoryTheory.Functor.map_comp]
    rfl

instance (α₀ : X.G) : MulAction (Aut α₀) (X.points α₀ P) :=
  MulAction.compHom _ (X.fundamentalGroupAction α₀ P)

/-- A function on the tropical points of a positive space is convex when, written in the
tropicalised coordinates of every coordinate system of the space, it is subadditive: if the
coordinates of `p₃` are the sums of those of `p₁` and `p₂`, then `F p₃ ≤ F p₁ + F p₂`.

See more: fock-goncharov-cluster-ensembles p.39
See more: fock-goncharov-cluster-ensembles p.39
Convention: the coordinate systems of `X` read at `α₀` are the charts `α` with a morphism `f : α ⟶ α₀`, as each such `f` transports the coordinates of `α`; for the space of an atlas there is one per chart. The addition of coordinates is the tropical product of the values on characters. -/
def IsConvex (α₀ : X.G) (A : Type w) [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
    {M : Type*} [Add M] [LE M] (F : X.points α₀ (Tropical Aᵒᵈ) → M) : Prop :=
  ∀ (α : X.G) (f : α ⟶ α₀) (l₁ l₂ l₃ : (X.ψ.obj α).Point (Tropical Aᵒᵈ)),
    (∀ v, l₃.toFun ((X.ψ.obj α).character v) =
      l₁.toFun ((X.ψ.obj α).character v) * l₂.toFun ((X.ψ.obj α).character v)) →
    F (X.ofChart f l₃) ≤ F (X.ofChart f l₁) + F (X.ofChart f l₂)

end PositiveSpace


local notation "𝕃" n:max => AddMonoidAlgebra ℚ (Fin n →₀ ℤ)

local notation "𝕩" j:max => AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)

namespace latticeTorus

variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]

instance isFractionRing :
    IsFractionRing (AddMonoidAlgebra ℚ Λ) (torusScheme ℚ Λ).functionField :=
  functionField_isFractionRing_of_affine (.of (AddMonoidAlgebra ℚ Λ))

end latticeTorus

abbrev PositiveTorus.standard (n : ℕ) : PositiveTorus := { Λ := Fin n →₀ ℤ }

def Scheme.Hom.functionFieldPullbackSelf {Y : Scheme.{0}} [IrreducibleSpace Y] (f : Y ⟶ Y)
    [IsOpenImmersion f] : Y.functionField ⟶ Y.functionField :=
  Y.presheaf.stalkSpecializes (specializes_of_eq (genericPoint_eq_of_isOpenImmersion f)) ≫
    f.stalkMap (genericPoint Y)


section DefinitionObligations

namespace latticeTorus

variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]

omit [Module.Free ℤ Λ] in
private theorem coeff_mul_nonneg {a b : AddMonoidAlgebra ℚ Λ} (ha : ∀ v, 0 ≤ a.coeff v)
    (hb : ∀ v, 0 ≤ b.coeff v) (v : Λ) : 0 ≤ (a * b).coeff v := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_nonneg fun m₁ _ => Finset.sum_nonneg fun m₂ _ => ?_
  dsimp only
  split_ifs
  exacts [mul_nonneg (ha m₁) (hb m₂), le_rfl]

omit [Module.Free ℤ Λ] in
private theorem add_ne_zero_of_nonneg {a b : AddMonoidAlgebra ℚ Λ} (ha0 : a ≠ 0)
    (ha : ∀ v, 0 ≤ a.coeff v) (hb : ∀ v, 0 ≤ b.coeff v) : a + b ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ : ∃ v, a.coeff v ≠ 0 := by
    by_contra! H
    exact ha0 (AddMonoidAlgebra.coeff_eq_zero.mp (Finsupp.ext H))
  have h' := congrArg (fun x : AddMonoidAlgebra ℚ Λ => x.coeff v) h
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at h'
  exact hv (le_antisymm (by linarith [hb v]) (ha v))

theorem ne_zero_of_mem_positiveRationalFunctions {f : (torusScheme ℚ Λ).functionField}
    (hf : f ∈ positiveRationalFunctions Λ) : f ≠ 0 := by
  obtain ⟨a, b, ha, -, -, -, h⟩ := hf
  rintro rfl
  rw [zero_mul, eq_comm] at h
  exact ha (IsFractionRing.injective (AddMonoidAlgebra ℚ Λ) _ (h.trans (map_zero _).symm))

omit [Module.Free ℤ Λ] in
private theorem coeff_one_nonneg (v : Λ) : 0 ≤ (1 : AddMonoidAlgebra ℚ Λ).coeff v := by
  classical
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

private theorem algebraMap_mem_positiveRationalFunctions {a : AddMonoidAlgebra ℚ Λ} (ha : a ≠ 0)
    (ha' : ∀ v, 0 ≤ a.coeff v) :
    algebraMap _ (torusScheme ℚ Λ).functionField a ∈ positiveRationalFunctions Λ := by
  classical
  refine ⟨a, 1, ha, one_ne_zero, ha', fun v => ?_, by rw [map_one, mul_one]⟩
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

theorem mul_mem_positiveRationalFunctions {f g : (torusScheme ℚ Λ).functionField}
    (hf : f ∈ positiveRationalFunctions Λ)
    (hg : g ∈ positiveRationalFunctions Λ) : f * g ∈ positiveRationalFunctions Λ := by
  obtain ⟨a₁, b₁, ha₁, hb₁, ha₁', hb₁', h₁⟩ := hf
  obtain ⟨a₂, b₂, ha₂, hb₂, ha₂', hb₂', h₂⟩ := hg
  refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero ha₁ ha₂, mul_ne_zero hb₁ hb₂, coeff_mul_nonneg ha₁' ha₂',
    coeff_mul_nonneg hb₁' hb₂', ?_⟩
  rw [map_mul, map_mul, ← h₁, ← h₂]
  ring

private theorem add_mem_positiveRationalFunctions {f g : (torusScheme ℚ Λ).functionField}
    (hf : f ∈ positiveRationalFunctions Λ)
    (hg : g ∈ positiveRationalFunctions Λ) : f + g ∈ positiveRationalFunctions Λ := by
  obtain ⟨a₁, b₁, ha₁, hb₁, ha₁', hb₁', h₁⟩ := hf
  obtain ⟨a₂, b₂, ha₂, hb₂, ha₂', hb₂', h₂⟩ := hg
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂,
    add_ne_zero_of_nonneg (mul_ne_zero ha₁ hb₂) (coeff_mul_nonneg ha₁' hb₂')
      (coeff_mul_nonneg ha₂' hb₁'),
    mul_ne_zero hb₁ hb₂, fun v => ?_, coeff_mul_nonneg hb₁' hb₂', ?_⟩
  · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_nonneg (coeff_mul_nonneg ha₁' hb₂' v) (coeff_mul_nonneg ha₂' hb₁' v)
  · rw [map_add, map_mul, map_mul, map_mul, ← h₁, ← h₂]
    ring

theorem inv_mem_positiveRationalFunctions {f : (torusScheme ℚ Λ).functionField}
    (hf : f ∈ positiveRationalFunctions Λ) :
    f⁻¹ ∈ positiveRationalFunctions Λ := by
  have hf0 := ne_zero_of_mem_positiveRationalFunctions hf
  obtain ⟨a, b, ha, hb, ha', hb', h⟩ := hf
  exact ⟨b, a, hb, ha, hb', ha', by rw [← h, ← mul_assoc, inv_mul_cancel₀ hf0, one_mul]⟩

private theorem map_single_of_basis {n : ℕ} {R : Type*} [CommRing R] (φ : 𝕃 n →+* R) (P : R → Prop)
    (h1 : P 1) (hmul : ∀ x y, P x → P y → P (x * y)) (hinv : ∀ x y, P x → x * y = 1 → P y)
    (hφ : ∀ j, P (φ (𝕩 j))) (v : Fin n →₀ ℤ) : P (φ (.single v 1)) := by
  let S : AddSubgroup (Fin n →₀ ℤ) :=
    { carrier := {v | P (φ (.single v 1))}
      zero_mem' := by
        change P (φ (.single 0 1))
        rw [← AddMonoidAlgebra.one_def, map_one]
        exact h1
      add_mem' := fun {v w} hv hw => by
        change P (φ (.single (v + w) 1))
        rw [← one_mul (1 : ℚ), ← AddMonoidAlgebra.single_mul_single, map_mul]
        exact hmul _ _ hv hw
      neg_mem' := fun {v} hv => by
        refine hinv _ _ hv ?_
        rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul,
          ← AddMonoidAlgebra.one_def, map_one] }
  change v ∈ S
  induction v using Finsupp.induction_linear with
  | zero => exact S.zero_mem
  | add v w hv hw => exact S.add_mem hv hw
  | single j k =>
    rw [← Finsupp.smul_single_one]
    exact S.zsmul_mem (hφ j) k

theorem map_mem_positiveRationalFunctions {Λ' : Type} [AddCommGroup Λ']
    (φ : AddMonoidAlgebra ℚ Λ' →+*
    (torusScheme ℚ Λ).functionField) (hφ : ∀ v, φ (.single v 1) ∈ positiveRationalFunctions Λ)
    {a : AddMonoidAlgebra ℚ Λ'} (ha : a ≠ 0) (ha' : ∀ v, 0 ≤ a.coeff v) :
    φ a ∈ positiveRationalFunctions Λ := by
  classical
  have hC : ∀ q : ℚ, 0 < q → φ (.single 0 q) ∈ positiveRationalFunctions Λ := fun q hq => by
    have e : φ.comp AddMonoidAlgebra.singleZeroRingHom =
        (algebraMap (AddMonoidAlgebra ℚ Λ) _).comp AddMonoidAlgebra.singleZeroRingHom :=
      Subsingleton.elim _ _
    rw [show φ (.single 0 q) = _ from RingHom.congr_fun e q]
    refine algebraMap_mem_positiveRationalFunctions (AddMonoidAlgebra.single_ne_zero.mpr hq.ne')
      fun v => ?_
    change 0 ≤ (AddMonoidAlgebra.single 0 q).coeff v
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> linarith
  suffices H : ∀ a : AddMonoidAlgebra ℚ Λ', (∀ v, 0 ≤ a.coeff v) →
      a = 0 ∨ φ a ∈ positiveRationalFunctions Λ from (H a ha').resolve_left ha
  intro a
  induction a using AddMonoidAlgebra.induction with
  | zero => exact fun _ => .inl rfl
  | single_add m r x hm hr ih =>
    intro hpos
    have hxm : x.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    have hr' : 0 < r := by
      have := hpos m
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, hxm, add_zero] at this
      exact lt_of_le_of_ne this (Ne.symm hr)
    have hx : ∀ v, 0 ≤ x.coeff v := fun v => by
      by_cases hv : v = m
      · rw [hv, hxm]
      · have := hpos v
        rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne hv, zero_add] at this
    have hs : φ (.single m r) ∈ positiveRationalFunctions Λ := by
      rw [show AddMonoidAlgebra.single m r = .single 0 r * .single m 1 by
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one], map_mul]
      exact mul_mem_positiveRationalFunctions (hC r hr') (hφ m)
    right
    rw [map_add]
    rcases ih hx with rfl | h
    · rwa [map_zero, add_zero]
    · exact add_mem_positiveRationalFunctions hs h

private theorem one_mem_positiveRationalFunctions :
    (1 : (torusScheme ℚ Λ).functionField) ∈ positiveRationalFunctions Λ :=
  ⟨1, 1, one_ne_zero, one_ne_zero, fun v => coeff_one_nonneg v, fun v => coeff_one_nonneg v,
    by rw [map_one, mul_one]⟩

theorem mapsTo_positiveRationalFunctions_of_basis {n : ℕ}
    (g : (torusScheme ℚ (Fin n →₀ ℤ)).functionField →+*
    (torusScheme ℚ Λ).functionField)
    (hg : ∀ j, g (algebraMap (𝕃 n) _ (𝕩 j)) ∈ positiveRationalFunctions Λ) :
    Set.MapsTo g (positiveRationalFunctions (Fin n →₀ ℤ)) (positiveRationalFunctions Λ) := by
  rintro f ⟨a, b, ha, hb, ha', hb', h⟩
  let φ := g.comp (algebraMap (𝕃 n) _)
  have hmono := map_single_of_basis φ (· ∈ positiveRationalFunctions Λ)
    one_mem_positiveRationalFunctions
    (fun _ _ => mul_mem_positiveRationalFunctions) (fun x y hx hxy => by
      rw [eq_inv_of_mul_eq_one_right hxy]; exact inv_mem_positiveRationalFunctions hx) hg
  have hφb := map_mem_positiveRationalFunctions φ hmono hb hb'
  have e : g f * φ b = φ a := by simp only [φ, RingHom.comp_apply, ← map_mul, h]
  rw [eq_div_of_mul_eq (ne_zero_of_mem_positiveRationalFunctions hφb) e, div_eq_mul_inv]
  exact mul_mem_positiveRationalFunctions (map_mem_positiveRationalFunctions φ hmono ha ha')
    (inv_mem_positiveRationalFunctions hφb)

end latticeTorus

namespace latticeTorus

variable {Λ₁ Λ₂ : Type} [AddCommGroup Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₁]
  [Module.Free ℤ Λ₂]

def monomialPullback (e : Λ₂ ≃+ Λ₁) :
    (torusScheme ℚ Λ₂).functionField ≃+* (torusScheme ℚ Λ₁).functionField :=
  IsFractionRing.ringEquivOfRingEquiv (A := AddMonoidAlgebra ℚ Λ₂) (B := AddMonoidAlgebra ℚ Λ₁)
    (AddMonoidAlgebra.domCongr ℚ ℚ e).toRingEquiv

theorem monomialPullback_algebraMap (e : Λ₂ ≃+ Λ₁) (a : AddMonoidAlgebra ℚ Λ₂) :
    monomialPullback e (algebraMap _ _ a) =
      algebraMap _ _ (AddMonoidAlgebra.domCongr ℚ ℚ e a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ a

omit [Module.Free ℤ Λ₁] [Module.Free ℤ Λ₂] in
private theorem coeff_domCongr_nonneg (e : Λ₂ ≃+ Λ₁) (a : AddMonoidAlgebra ℚ Λ₂)
    (ha : ∀ v, 0 ≤ a.coeff v) (v : Λ₁) : 0 ≤ (AddMonoidAlgebra.domCongr ℚ ℚ e a).coeff v := by
  obtain ⟨w, rfl⟩ := e.surjective v
  simpa [AddMonoidAlgebra.domCongr] using ha w

private theorem mapsTo_monomialPullback (e : Λ₂ ≃+ Λ₁) :
    Set.MapsTo (monomialPullback e) (positiveRationalFunctions Λ₂)
      (positiveRationalFunctions Λ₁) := by
  rintro f ⟨a, b, ha, hb, ha', hb', h⟩
  refine ⟨_, _, (AddMonoidAlgebra.domCongr ℚ ℚ e).injective.ne ha |>.trans_eq (map_zero _),
    (AddMonoidAlgebra.domCongr ℚ ℚ e).injective.ne hb |>.trans_eq (map_zero _),
    coeff_domCongr_nonneg e a ha', coeff_domCongr_nonneg e b hb', ?_⟩
  rw [← monomialPullback_algebraMap, ← monomialPullback_algebraMap, ← map_mul, h]

end latticeTorus

section FunctionFieldMap

variable {Y : Scheme.{0}} [IrreducibleSpace Y]

private theorem Scheme.Hom.functionFieldPullbackSelf_id :
    (𝟙 Y : Y ⟶ Y).functionFieldPullbackSelf = 𝟙 _ := by
  rw [Scheme.Hom.functionFieldPullbackSelf, Scheme.Hom.stalkMap_id]
  exact (Category.comp_id _).trans (TopCat.Presheaf.stalkSpecializes_refl _ _)

private theorem Scheme.Hom.functionFieldPullbackSelf_comp (f g : Y ⟶ Y) [IsOpenImmersion f]
    [IsOpenImmersion g] :
    (f ≫ g).functionFieldPullbackSelf = g.functionFieldPullbackSelf ≫ f.functionFieldPullbackSelf := by
  simp only [Scheme.Hom.functionFieldPullbackSelf, Scheme.Hom.stalkMap_comp, Category.assoc]
  rw [← Scheme.Hom.stalkSpecializes_stalkMap_assoc g _ _
    (specializes_of_eq (genericPoint_eq_of_isOpenImmersion f)),
    TopCat.Presheaf.stalkSpecializes_comp_assoc]
  rfl

@[reassoc]
private theorem Scheme.Hom.SpecMap_functionFieldPullbackSelf (f : Y ⟶ Y) [IsOpenImmersion f] :
    Spec.map f.functionFieldPullbackSelf ≫ Y.fromSpecStalk (genericPoint Y) =
      Y.fromSpecStalk (genericPoint Y) ≫ f := by
  rw [Scheme.Hom.functionFieldPullbackSelf, Spec.map_comp, Category.assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

private theorem Scheme.PartialMap.fromFunctionField_eq_of_fac {Z : Scheme.{0}}
    (F G : Y.PartialMap Z) (h : Y ⟶ Y) [IsOpenImmersion h]
    (H : ∃ k : F.domain.toScheme ⟶ G.domain.toScheme,
      k ≫ G.domain.ι = F.domain.ι ≫ h ∧ F.hom = k ≫ G.hom) :
    F.fromFunctionField = Spec.map h.functionFieldPullbackSelf ≫ G.fromFunctionField := by
  obtain ⟨k, hk, hF⟩ := H
  simp only [Scheme.PartialMap.fromSpecStalkOfMem, hF]
  have : F.domain.fromSpecStalkOfMem (genericPoint Y)
      ((genericPoint_specializes _).mem_open F.domain.2 F.dense_domain.nonempty.choose_spec) ≫ k =
      Spec.map h.functionFieldPullbackSelf ≫ G.domain.fromSpecStalkOfMem (genericPoint Y)
      ((genericPoint_specializes _).mem_open G.domain.2 G.dense_domain.nonempty.choose_spec) := by
    rw [← cancel_mono G.domain.ι, Category.assoc, hk, Category.assoc,
      Scheme.Opens.fromSpecStalkOfMem_ι_assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.Hom.SpecMap_functionFieldPullbackSelf]
  rw [reassoc_of% this]

omit [IrreducibleSpace Y] in
private theorem Scheme.PartialIso.trans_ofIso_source_le {X : Scheme.{0}} (ψ : X.PartialIso Y)
    (g : Y ≅ Y) : (ψ.trans (.ofIso g)).source ≤ ψ.source := by
  dsimp only [Scheme.PartialIso.trans, Scheme.PartialIso.trans',
    Scheme.PartialIso.restrictTarget, Scheme.PartialIso.restrictSource, Scheme.PartialIso.symm]
  exact ψ.source.ι_image_le _

omit [IrreducibleSpace Y] in
private theorem Scheme.PartialIso.trans_ofIso_iso_hom_ι {X : Scheme.{0}} (ψ : X.PartialIso Y)
    (g : Y ≅ Y) :
    (ψ.trans (.ofIso g)).iso.hom ≫ (ψ.trans (.ofIso g)).target.ι =
      X.homOfLE (ψ.trans_ofIso_source_le g) ≫ ψ.iso.hom ≫ ψ.target.ι ≫ g.hom := by
  dsimp only [Scheme.PartialIso.trans, Scheme.PartialIso.trans',
    Scheme.PartialIso.restrictTarget, Scheme.PartialIso.restrictSource, Scheme.PartialIso.symm,
    Scheme.PartialIso.ofIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Scheme.isoOfEq_rfl, Iso.refl_hom, Category.id_comp]
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Hom.isoImage_hom_ι,
    Hom.isoImage_hom_ι_assoc, topIso_hom, toIso_inv_ι, Category.comp_id,
    Opens.isoOfLE_inv_ι_assoc, Opens.isoOfLE_hom_ι_assoc]
  simp only [← Category.assoc]
  refine congrArg (· ≫ g.hom) (congrArg (· ≫ ψ.target.ι) ?_)
  rw [← cancel_mono ψ.iso.inv, ← cancel_mono ψ.source.ι]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Hom.isoImage_inv_ι_assoc, Hom.isoImage_inv_ι]
  exact (X.homOfLE_ι _).symm

private theorem Scheme.PartialIso.coordinates_trans_ofIso {n : ℕ}
    (ψ : (standardTorus n).PartialIso Y) (g : Y ≅ Y) :
    (ψ.trans (.ofIso g)).coordinates = (g.inv.functionFieldPullbackSelf).hom.comp ψ.coordinates := by
  have hff : (ψ.trans (.ofIso g)).symm.toRationalMap.fromFunctionField =
      Spec.map g.inv.functionFieldPullbackSelf ≫ ψ.symm.toRationalMap.fromFunctionField := by
    rw [Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.RationalMap.fromFunctionField_toRationalMap]
    refine Scheme.PartialMap.fromFunctionField_eq_of_fac _ _ g.inv
      ⟨(ψ.trans (.ofIso g)).iso.inv ≫ (standardTorus n).homOfLE (ψ.trans_ofIso_source_le g) ≫
        ψ.iso.hom, ?_, ?_⟩
    · have h : ((ψ.trans (.ofIso g)).iso.inv ≫
          (standardTorus n).homOfLE (ψ.trans_ofIso_source_le g) ≫ ψ.iso.hom) ≫ ψ.target.ι =
          (ψ.trans (.ofIso g)).target.ι ≫ g.inv := by
        rw [← cancel_epi (ψ.trans (.ofIso g)).iso.hom, reassoc_of% ψ.trans_ofIso_iso_hom_ι g,
          Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
        simp only [Category.assoc]
      exact h
    · have h : (ψ.trans (.ofIso g)).iso.inv ≫ (ψ.trans (.ofIso g)).source.ι =
          ((ψ.trans (.ofIso g)).iso.inv ≫
            (standardTorus n).homOfLE (ψ.trans_ofIso_source_le g) ≫ ψ.iso.hom) ≫
            ψ.iso.inv ≫ ψ.source.ι := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Scheme.homOfLE_ι]
      exact h
  rw [Scheme.PartialIso.coordinates, Scheme.PartialIso.coordinates, hff, Scheme.Hom.comp_appTop,
    Category.assoc, Scheme.ΓSpecIso_naturality]
  rfl

private theorem Scheme.Hom.functionFieldPullbackSelf_hom_inv (g : Y ≅ Y) (y : Y.functionField) :
    g.hom.functionFieldPullbackSelf.hom (g.inv.functionFieldPullbackSelf.hom y) = y := by
  have h := Scheme.Hom.functionFieldPullbackSelf_comp g.hom g.inv
  simp only [Iso.hom_inv_id, Scheme.Hom.functionFieldPullbackSelf_id] at h
  exact (congrArg (fun φ => φ.hom y) h).symm

private theorem Scheme.Hom.functionFieldPullbackSelf_eq_self_of_eq_one {g : Y ≅ Y} (hg : g = Iso.refl Y)
    (y : Y.functionField) : g.hom.functionFieldPullbackSelf.hom y = y := by
  subst hg
  change (𝟙 Y : Y ⟶ Y).functionFieldPullbackSelf.hom y = y
  rw [Scheme.Hom.functionFieldPullbackSelf_id]
  rfl

private theorem Scheme.Hom.functionFieldPullbackSelf_mul {g h k : Y ≅ Y} (hk : k = h ≪≫ g)
    (y : Y.functionField) :
    k.hom.functionFieldPullbackSelf.hom y = h.hom.functionFieldPullbackSelf.hom (g.hom.functionFieldPullbackSelf.hom y) := by
  subst hk
  change (h.hom ≫ g.hom).functionFieldPullbackSelf.hom y = _
  rw [Scheme.Hom.functionFieldPullbackSelf_comp]
  rfl

end FunctionFieldMap

private theorem Scheme.PartialIso.isUnit_coordinates {n : ℕ} {Y : Scheme.{0}} [IrreducibleSpace Y]
    (ψ : (standardTorus n).PartialIso Y) {a : 𝕃 n} (ha : a ≠ 0) :
    IsUnit (ψ.coordinates a) := by
  set φ := ψ.symm.toRationalMap.fromFunctionField with hφ
  have key : ∀ {R S : CommRingCat} (f : R ⟶ S),
      (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop ≫ (Scheme.ΓSpecIso S).hom = f := by
    intro R S f
    simp only [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have hc : ψ.coordinates = (Spec.preimage φ).hom := by
    have := key (Spec.preimage φ)
    rw [Spec.map_preimage] at this
    exact congrArg CommRingCat.Hom.hom this
  have hne : Nonempty ψ.target := (ψ.dense_target.nonempty).to_subtype
  have : IsIntegral ψ.target := isIntegral_of_isOpenImmersion (ψ.iso.inv ≫ ψ.source.ι)
  let pt : Spec (Y.presheaf.stalk (genericPoint Y)) := IsLocalRing.closedPoint _
  have hpt : φ pt = genericPoint (standardTorus n) := by
    have hx : genericPoint Y ∈ ψ.target :=
      (genericPoint_spec Y).mem_open_set_iff ψ.target.2 |>.mpr (by
        rw [Set.univ_inter]; exact ψ.dense_target.nonempty)
    have h1 : ψ.target.fromSpecStalkOfMem (genericPoint Y) hx pt = genericPoint ψ.target := by
      apply ψ.target.ι.isOpenEmbedding.injective
      rw [genericPoint_eq_of_isOpenImmersion ψ.target.ι, ← Scheme.Hom.comp_apply,
        Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.fromSpecStalk_closedPoint]
    rw [hφ, Scheme.RationalMap.fromFunctionField_toRationalMap]
    change (ψ.target.fromSpecStalkOfMem (genericPoint Y) hx ≫ ψ.iso.inv ≫ ψ.source.ι) pt = _
    rw [Scheme.Hom.comp_apply, h1, genericPoint_eq_of_isOpenImmersion]
  have hbot : PrimeSpectrum.comap (Spec.preimage φ).hom pt = ⊥ := by
    rw [← genericPoint_eq_bot_of_affine, ← hpt]
    conv_rhs => rw [← Spec.map_preimage φ]
    rfl
  by_contra hu
  have hm : ψ.coordinates a ∈ IsLocalRing.maximalIdeal Y.functionField :=
    (IsLocalRing.mem_maximalIdeal _).2 hu
  rw [hc] at hm
  have : a ∈ (⊥ : PrimeSpectrum (𝕃 n)).asIdeal := by
    rw [← hbot]; exact hm
  exact ha this

namespace PositiveAtlas

variable {Y : Scheme.{0}} [IrreducibleSpace Y] {n : ℕ} (A : PositiveAtlas Y n)

def coordinateFieldMap (α : A.Index) :
    (torusScheme ℚ (Fin n →₀ ℤ)).functionField →+* Y.functionField :=
  IsLocalization.lift (M := nonZeroDivisors (𝕃 n)) (g := (A.chart α).coordinates)
    fun y => (A.chart α).isUnit_coordinates (nonZeroDivisors.ne_zero y.2)

private theorem coordinateFieldMap_algebraMap (α : A.Index) (a : 𝕃 n) :
    A.coordinateFieldMap α (algebraMap _ _ a) = (A.chart α).coordinates a :=
  IsLocalization.lift_eq _ _

private theorem coordinateFieldMap_injective (α : A.Index) :
    Function.Injective (A.coordinateFieldMap α) :=
  (A.coordinateFieldMap α).injective

private theorem mem_range_of_mul_eq_one (α : A.Index) {x y : Y.functionField}
    (hx : x ∈ (A.coordinateFieldMap α).range) (h : x * y = 1) :
    y ∈ (A.coordinateFieldMap α).range := by
  obtain ⟨z, rfl⟩ := hx
  have hz : z ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at h
    exact zero_ne_one h
  refine ⟨z⁻¹, ?_⟩
  calc _ = A.coordinateFieldMap α z⁻¹ * (A.coordinateFieldMap α z * y) := by rw [h, mul_one]
    _ = y := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hz, map_one, one_mul]

private theorem coordinates_mem_range (α β : A.Index) (a : 𝕃 n) :
    (A.chart β).coordinates a ∈ (A.coordinateFieldMap α).range := by
  classical
  have hbasis : ∀ j, (A.chart β).coordinates (𝕩 j) ∈ (A.coordinateFieldMap α).range := fun j => by
    obtain ⟨a, b, -, hb, -, -, -, h⟩ := A.isPositiveFraction_coordinates α β j
    have hb' : algebraMap (𝕃 n) (torusScheme ℚ (Fin n →₀ ℤ)).functionField b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hb
    refine ⟨algebraMap _ _ a / algebraMap _ _ b,
      (A.chart α).isUnit_coordinates hb |>.mul_left_injective ?_⟩
    dsimp only
    rw [h, ← A.coordinateFieldMap_algebraMap α b, ← map_mul, div_mul_cancel₀ _ hb',
      A.coordinateFieldMap_algebraMap]
  have hmono := latticeTorus.map_single_of_basis (A.chart β).coordinates
    (· ∈ (A.coordinateFieldMap α).range) (Subring.one_mem _) (fun _ _ => Subring.mul_mem _)
    (fun _ _ => A.mem_range_of_mul_eq_one α) hbasis
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact Subring.zero_mem _
  | add a b ha hb => rw [map_add]; exact Subring.add_mem _ ha hb
  | single v q =>
    rw [show AddMonoidAlgebra.single v q = .single 0 q * .single v 1 by
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one], map_mul]
    refine Subring.mul_mem _ ⟨algebraMap (𝕃 n) _ (AddMonoidAlgebra.single 0 q), ?_⟩ (hmono v)
    rw [coordinateFieldMap_algebraMap]
    exact RingHom.congr_fun (Subsingleton.elim
      ((A.chart α).coordinates.comp AddMonoidAlgebra.singleZeroRingHom)
      ((A.chart β).coordinates.comp AddMonoidAlgebra.singleZeroRingHom)) q

private theorem range_coordinateFieldMap_le (α β : A.Index) :
    (A.coordinateFieldMap β).range ≤ (A.coordinateFieldMap α).range := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝕃 n) x
  have hb0 : algebraMap (𝕃 n) (torusScheme ℚ (Fin n →₀ ℤ)).functionField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.ne_zero hb)
  have hu := (A.chart β).isUnit_coordinates (nonZeroDivisors.ne_zero hb)
  have e : A.coordinateFieldMap β (algebraMap _ _ a / algebraMap _ _ b) =
      (A.chart β).coordinates a * ↑hu.unit⁻¹ := by
    rw [← A.coordinateFieldMap_algebraMap β a, ← div_mul_cancel₀ (algebraMap _ _ a) hb0,
      map_mul, A.coordinateFieldMap_algebraMap β b, mul_div_cancel_right₀ _ hb0, mul_assoc]
    rw [hu.mul_val_inv, mul_one]
  rw [e]
  exact Subring.mul_mem _ (A.coordinates_mem_range α β a)
    (A.mem_range_of_mul_eq_one α (A.coordinates_mem_range α β b) hu.mul_val_inv)

private def coordinateFieldEquiv (α : A.Index) :
    (torusScheme ℚ (Fin n →₀ ℤ)).functionField ≃+* (A.coordinateFieldMap α).range :=
  RingEquiv.ofBijective (A.coordinateFieldMap α).rangeRestrict
    ⟨fun _ _ h => A.coordinateFieldMap_injective α (congrArg Subtype.val h),
      (A.coordinateFieldMap α).rangeRestrict_surjective⟩

def transition (α β : A.Index) :
    (torusScheme ℚ (Fin n →₀ ℤ)).functionField ≃+* (torusScheme ℚ (Fin n →₀ ℤ)).functionField :=
  (A.coordinateFieldEquiv β).trans ((RingEquiv.subringCongr
    (le_antisymm (A.range_coordinateFieldMap_le α β) (A.range_coordinateFieldMap_le β α))).trans
      (A.coordinateFieldEquiv α).symm)

private theorem coordinateFieldMap_transition (α β : A.Index) (x) :
    A.coordinateFieldMap α (A.transition α β x) = A.coordinateFieldMap β x :=
  congrArg Subtype.val ((A.coordinateFieldEquiv α).apply_symm_apply _)

theorem mapsTo_transition (α β : A.Index) :
    Set.MapsTo (A.transition α β) (latticeTorus.positiveRationalFunctions (Fin n →₀ ℤ))
      (latticeTorus.positiveRationalFunctions (Fin n →₀ ℤ)) :=
  latticeTorus.mapsTo_positiveRationalFunctions_of_basis (A.transition α β).toRingHom fun j => by
    obtain ⟨a, b, ha, hb, ha', hb', -, h⟩ := A.isPositiveFraction_coordinates α β j
    refine ⟨a, b, ha, hb, ha', hb', A.coordinateFieldMap_injective α ?_⟩
    rw [map_mul]
    change A.coordinateFieldMap α (A.transition α β _) * _ = _
    rw [coordinateFieldMap_transition, coordinateFieldMap_algebraMap,
      coordinateFieldMap_algebraMap, coordinateFieldMap_algebraMap, h]

theorem transition_self (α : A.Index) (x) : A.transition α α x = x :=
  A.coordinateFieldMap_injective α (A.coordinateFieldMap_transition α α x)

theorem transition_transition (α β γ : A.Index) (x) :
    A.transition α β (A.transition β γ x) = A.transition α γ x :=
  A.coordinateFieldMap_injective α (by rw [coordinateFieldMap_transition,
    coordinateFieldMap_transition, coordinateFieldMap_transition])

private theorem coordinateFieldMap_monomialPullback_transition {g : Y ≅ Y} {α α' : A.Index}
    {e : (Fin n →₀ ℤ) ≃+ (Fin n →₀ ℤ)}
    (he : ((A.chart α).trans (.ofIso g)).coordinates =
      (A.chart α').coordinates.comp (AddMonoidAlgebra.domCongr ℚ ℚ e).toRingEquiv.toRingHom)
    (β : A.Index) (x) :
    A.coordinateFieldMap α (latticeTorus.monomialPullback e.symm (A.transition α' β x)) =
      g.hom.functionFieldPullbackSelf.hom (A.coordinateFieldMap β x) := by
  rw [← A.coordinateFieldMap_transition α' β x]
  generalize A.transition α' β x = y
  have h : (A.coordinateFieldMap α).comp (latticeTorus.monomialPullback e.symm).toRingHom =
      g.hom.functionFieldPullbackSelf.hom.comp (A.coordinateFieldMap α') := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (𝕃 n)) (RingHom.ext fun a => ?_)
    have ha := congrArg (fun φ : 𝕃 n →+* Y.functionField =>
      g.hom.functionFieldPullbackSelf.hom (φ (AddMonoidAlgebra.domCongr ℚ ℚ e.symm a))) he
    simp only [Scheme.PartialIso.coordinates_trans_ofIso, RingHom.comp_apply,
      Scheme.Hom.functionFieldPullbackSelf_hom_inv] at ha
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      latticeTorus.monomialPullback_algebraMap, coordinateFieldMap_algebraMap]
    rw [ha]
    congr 3
    exact (AddMonoidAlgebra.domCongr ℚ ℚ e).apply_symm_apply a
  exact RingHom.congr_fun h y

theorem monomialPullback_transition_of_one {g : Y ≅ Y} (hg : g = Iso.refl Y) {α α' : A.Index}
    {e : (Fin n →₀ ℤ) ≃+ (Fin n →₀ ℤ)}
    (he : ((A.chart α).trans (.ofIso g)).coordinates =
      (A.chart α').coordinates.comp (AddMonoidAlgebra.domCongr ℚ ℚ e).toRingEquiv.toRingHom)
    (β : A.Index) (x) :
    latticeTorus.monomialPullback e.symm (A.transition α' β x) = A.transition α β x :=
  A.coordinateFieldMap_injective α <| by
    rw [A.coordinateFieldMap_monomialPullback_transition he,
      Scheme.Hom.functionFieldPullbackSelf_eq_self_of_eq_one hg, coordinateFieldMap_transition]

end PositiveAtlas

end DefinitionObligations


def PositiveTorus.monomialIso {H₁ H₂ : PositiveTorus} (e : H₂.Λ ≃+ H₁.Λ) :
    PositiveBirationalIso H₁ H₂ where
  pullback := latticeTorus.monomialPullback e
  mapsTo_pullback := latticeTorus.mapsTo_monomialPullback e
  mapsTo_pullback_symm := by
    rw [latticeTorus.monomialPullback, IsFractionRing.ringEquivOfRingEquiv_symm]
    exact latticeTorus.mapsTo_monomialPullback e.symm

namespace PositiveAtlas

variable {Y : Scheme.{0}} [IrreducibleSpace Y] {n : ℕ} (A : PositiveAtlas Y n)

def transitionIso (α β : A.Index) :
    PositiveBirationalIso (PositiveTorus.standard n) (PositiveTorus.standard n) where
  pullback := A.transition α β
  mapsTo_pullback := A.mapsTo_transition α β
  mapsTo_pullback_symm f hf := by
    have e : (A.transition α β).symm f = A.transition β α f := by
      apply (A.transition α β).injective
      rw [RingEquiv.apply_symm_apply, transition_transition, transition_self]
    rw [e]
    exact A.mapsTo_transition β α hf

abbrev CoordinateGroupoid (A : PositiveAtlas Y n) : Type := Codiscrete A.Index

instance : Groupoid A.CoordinateGroupoid :=
  Groupoid.ofHomUnique fun {_ _} => Codiscrete.uniqueHom _ _

instance : IsPreconnected A.CoordinateGroupoid :=
  zigzag_isPreconnected fun _ _ => Zigzag.of_hom ⟨⟩

def toPositiveSpace : PositiveSpace.{0} where
  G := A.CoordinateGroupoid
  ψ :=
    { obj := fun _ => (PositiveTorus.standard n : PositiveTorus.Birational)
      map := fun {α β} _ => A.transitionIso α.as β.as
      map_id := fun α => PositiveBirationalIso.ext <| RingEquiv.ext fun x =>
        A.transition_self α.as x
      map_comp := fun {α β γ} _ _ => PositiveBirationalIso.ext <| RingEquiv.ext fun x =>
        (A.transition_transition α.as β.as γ.as x).symm }

def toPositiveSpaceOfEquivariant {Γ : Type} [Group Γ] [MulAction Γ A.Index] {ρ : Γ →* Aut Y}
    (hA : A.IsEquivariant Γ ρ) : PositiveSpace.{0} where
  G := Codiscrete A.Index × SingleObj Γ
  isPreconnected := zigzag_isPreconnected fun _ _ => Zigzag.of_hom (⟨⟩, (1 : Γ))
  ψ :=
    { obj := fun _ => (PositiveTorus.standard n : PositiveTorus.Birational)
      map := fun {a b} f =>
        (show @Quiver.Hom PositiveTorus.Birational _ (PositiveTorus.standard n)
          (PositiveTorus.standard n) from PositiveTorus.monomialIso
            (hA (show Γ from f.2) a.1.as).choose.symm) ≫
        A.transitionIso ((show Γ from f.2) • a.1.as) b.1.as
      map_id := fun a => PositiveBirationalIso.ext <| RingEquiv.ext fun x =>
        A.coordinateFieldMap_injective a.1.as <|
          (A.coordinateFieldMap_monomialPullback_transition (hA 1 a.1.as).choose_spec a.1.as
            x).trans (Scheme.Hom.functionFieldPullbackSelf_eq_self_of_eq_one (map_one ρ) _)
      map_comp := fun {a b c} f g => PositiveBirationalIso.ext <| RingEquiv.ext fun x =>
        A.coordinateFieldMap_injective a.1.as <| by
          refine (A.coordinateFieldMap_monomialPullback_transition
            (hA ((show Γ from g.2) * (show Γ from f.2)) a.1.as).choose_spec c.1.as x).trans ?_
          refine (Scheme.Hom.functionFieldPullbackSelf_mul (map_mul ρ _ _) _).trans ?_
          refine Eq.trans ?_ (A.coordinateFieldMap_monomialPullback_transition
            (hA (show Γ from f.2) a.1.as).choose_spec b.1.as _).symm
          exact congrArg _ (A.coordinateFieldMap_monomialPullback_transition
            (hA (show Γ from g.2) b.1.as).choose_spec c.1.as x).symm }

end PositiveAtlas

end AlgebraicGeometry

def Function.IsSubadditive {L M : Type*} [Add L] [Add M] [LE M] (F : L → M) : Prop :=
  ∀ l₁ l₂, F (l₁ + l₂) ≤ F l₁ + F l₂

def HahnSeries.positiveLaurentSeries : Set (HahnSeries ℤ ℝ) := {f | 0 < f.leadingCoeff}

def HahnSeries.tropicalValuation (f : HahnSeries.positiveLaurentSeries) : Tropical ℤᵒᵈ :=
  Tropical.trop (OrderDual.toDual (-(f : HahnSeries ℤ ℝ).order))

/-- The tropical valuation of a positive Laurent series is, untropicalised, minus its order. -/
theorem HahnSeries.untrop_tropicalValuation (f : HahnSeries.positiveLaurentSeries) :
    OrderDual.ofDual (Tropical.untrop (HahnSeries.tropicalValuation f)) =
      -(f : HahnSeries ℤ ℝ).order :=
  rfl
